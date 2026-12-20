//! Differential oracle driver for unmodified `solana-sbpf = "=0.23.0"` (sBPF V3)
//! speaking Diffo's line-delimited JSONL worker protocol.

use std::io::{self, BufRead, Write};
use std::ptr::NonNull;
use std::sync::Arc;

use diffo_core::message::Answer;
use diffo_core::value::Value;
use num_bigint::BigInt;
use serde::Deserialize;
use solana_sbpf::{
    ebpf::{MM_HEAP_START, MM_INPUT_START, MM_RODATA_START, MM_STACK_START},
    elf::Executable,
    error::{EbpfError, ProgramResult, StableResult},
    memory_region::{AccessType, HostBuffer, MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, FunctionRegistry, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};

const VERIFY_THEOREM: &str = "LeanSVM.SBPF.RequisiteVerifier.verifyProgram_size_aligned";
const EXEC_THEOREM: &str = "LeanSVM.SBPF.V3Machine.v3_agrees_with_raw";

const MAX_TEXT_BYTES: usize = 2048;
const MAX_REGION_BYTES: usize = 4096;
const MAX_CU_BUDGET: u64 = 10_000;
const HEAP_LEN: usize = 4096;

struct VmContext {
    remaining: u64,
    mapping: MemoryMapping,
}

impl ContextObject for VmContext {
    fn consume(&mut self, amount: u64) {
        self.remaining = self.remaining.saturating_sub(amount);
    }

    fn get_remaining(&self) -> u64 {
        self.remaining
    }

    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        NonNull::from(&mut self.mapping)
    }
}

fn mem_op_cu(len: u64) -> u64 {
    10u64.max(len / 250)
}

solana_sbpf::declare_builtin_function!(
    SysAbort,
    fn rust(
        _ctx: &mut VmContext,
        _a: u64,
        _b: u64,
        _c: u64,
        _d: u64,
        _e: u64,
    ) -> Result<u64, Box<dyn std::error::Error>> {
        Err("Abort".into())
    }
);

solana_sbpf::declare_builtin_function!(
    SysLog64,
    fn rust(
        ctx: &mut VmContext,
        _a: u64,
        _b: u64,
        _c: u64,
        _d: u64,
        _e: u64,
    ) -> Result<u64, Box<dyn std::error::Error>> {
        if ctx.remaining < 100 {
            ctx.remaining = 0;
            return Err("ComputationalBudgetExceeded".into());
        }
        ctx.consume(100);
        Ok(0)
    }
);

solana_sbpf::declare_builtin_function!(
    SysMemset,
    fn rust(
        ctx: &mut VmContext,
        dst: u64,
        val: u64,
        len: u64,
        _d: u64,
        _e: u64,
    ) -> Result<u64, Box<dyn std::error::Error>> {
        let cost = mem_op_cu(len);
        if ctx.remaining < cost {
            ctx.remaining = 0;
            return Err("ComputationalBudgetExceeded".into());
        }
        ctx.consume(cost);
        if dst == 0 && len != 0 {
            return Err("InvalidMemoryRegion".into());
        }
        if len == 0 {
            return Ok(0);
        }
        match ctx.mapping.map(AccessType::Store, dst, len) {
            StableResult::Ok(HostBuffer::Mutable(ptr)) => {
                // SAFETY: `ptr` points into our live `stack`, `heap`, or `input` buffer for `len` bytes.
                let slice = unsafe { &mut *ptr };
                slice.fill(val as u8);
                Ok(0)
            }
            StableResult::Ok(HostBuffer::Immutable(_)) => Err("AccessViolation".into()),
            StableResult::Err(_) => Err("AccessViolation".into()),
        }
    }
);

solana_sbpf::declare_builtin_function!(
    SysMemcpy,
    fn rust(
        ctx: &mut VmContext,
        dst: u64,
        src: u64,
        len: u64,
        _d: u64,
        _e: u64,
    ) -> Result<u64, Box<dyn std::error::Error>> {
        let cost = mem_op_cu(len);
        if ctx.remaining < cost {
            ctx.remaining = 0;
            return Err("ComputationalBudgetExceeded".into());
        }
        ctx.consume(cost);
        if len != 0 {
            let non_overlapping = match (dst.checked_add(len), src.checked_add(len)) {
                (Some(dst_end), Some(src_end)) => dst_end <= src || src_end <= dst,
                _ => false,
            };
            if !non_overlapping {
                return Err("CopyOverlapping".into());
            }
        }
        if len == 0 {
            return Ok(0);
        }
        let src_bytes: Vec<u8> = match ctx.mapping.map(AccessType::Load, src, len) {
            StableResult::Ok(HostBuffer::Immutable(ptr)) => unsafe { (&*ptr).to_vec() },
            StableResult::Ok(HostBuffer::Mutable(ptr)) => unsafe { (&*ptr).to_vec() },
            StableResult::Err(_) => return Err("AccessViolation".into()),
        };
        match ctx.mapping.map(AccessType::Store, dst, len) {
            StableResult::Ok(HostBuffer::Mutable(ptr)) => {
                let dst_slice = unsafe { &mut *ptr };
                dst_slice.copy_from_slice(&src_bytes);
                Ok(0)
            }
            StableResult::Ok(HostBuffer::Immutable(_)) => Err("AccessViolation".into()),
            StableResult::Err(_) => Err("AccessViolation".into()),
        }
    }
);

fn build_v3_loader() -> Result<Arc<BuiltinProgram<VmContext>>, String> {
    let mut loader = BuiltinProgram::<VmContext>::new_loader(Config {
        aligned_memory_mapping: true,
        enable_stack_frame_gaps: false,
        ..Config::default()
    });
    loader
        .register_definition::<SysAbort>("abort")
        .map_err(|e| e.to_string())?;
    loader
        .register_definition::<SysLog64>("sol_log_64_")
        .map_err(|e| e.to_string())?;
    loader
        .register_definition::<SysLog64>("sol_log_compute_units_")
        .map_err(|e| e.to_string())?;
    loader
        .register_definition::<SysMemset>("sol_memset_")
        .map_err(|e| e.to_string())?;
    loader
        .register_definition::<SysMemcpy>("sol_memcpy_")
        .map_err(|e| e.to_string())?;
    Ok(Arc::new(loader))
}

fn run_verify_v3(
    loader: &Arc<BuiltinProgram<VmContext>>,
    value: &Value,
) -> Result<Answer, String> {
    let Value::Record(fields) = value else {
        return Ok(Answer::Rejected("setup".into()));
    };
    if fields.len() != 1 || fields.iter().all(|(k, _)| k != "text") {
        return Err("expected record fields [\"text\"]".into());
    }
    let (_, raw_text) = fields.iter().next().unwrap();
    let Value::Bytes(code) = raw_text else {
        return Ok(Answer::Rejected("setup".into()));
    };
    if code.len() > MAX_TEXT_BYTES {
        return Ok(Answer::Rejected("budget".into()));
    }
    let accepted = Executable::from_text_bytes(
        code,
        loader.clone(),
        SBPFVersion::V3,
        FunctionRegistry::default(),
    )
    .is_ok_and(|exe| exe.verify::<RequisiteVerifier>().is_ok());

    if accepted {
        Ok(Answer::Ok(Value::Bool(true)))
    } else {
        Ok(Answer::Ok(Value::Str("reject".into())))
    }
}

fn run_exec_v3(loader: &Arc<BuiltinProgram<VmContext>>, value: &Value) -> Result<Answer, String> {
    let Value::Record(fields) = value else {
        return Ok(Answer::Rejected("setup".into()));
    };
    let expected = ["text", "rodata", "mem_in", "cu"];
    if fields.len() != expected.len()
        || !expected
            .iter()
            .all(|want| fields.iter().any(|(k, _)| k == *want))
    {
        return Err("expected record fields [\"text\", \"rodata\", \"mem_in\", \"cu\"]".into());
    }
    let get = |key: &str| fields.iter().find(|(k, _)| *k == key).unwrap().1;
    let (Value::Bytes(code), Value::Bytes(rodata), Value::Bytes(mem_in), Value::Int(cu_big)) =
        (get("text"), get("rodata"), get("mem_in"), get("cu"))
    else {
        return Ok(Answer::Rejected("setup".into()));
    };
    let Ok(cu): Result<u64, _> = cu_big.try_into() else {
        return Ok(Answer::Rejected("setup".into()));
    };
    if code.len() > MAX_TEXT_BYTES
        || rodata.len() > MAX_REGION_BYTES
        || mem_in.len() > MAX_REGION_BYTES
        || cu > MAX_CU_BUDGET
    {
        return Ok(Answer::Rejected("budget".into()));
    }

    let Ok(exe) = Executable::from_text_bytes(
        code,
        loader.clone(),
        SBPFVersion::V3,
        FunctionRegistry::default(),
    ) else {
        return Ok(Answer::Rejected("setup".into()));
    };
    if exe.verify::<RequisiteVerifier>().is_err() {
        return Ok(Answer::Rejected("setup".into()));
    }

    let cfg = exe.get_config();
    let mut stack = vec![0u8; cfg.stack_size()];
    let mut heap = vec![0u8; HEAP_LEN];
    let mut input_buf = mem_in.clone();

    let mut regions = Vec::with_capacity(4);
    if !rodata.is_empty() {
        regions.push(MemoryRegion::new(
            std::ptr::from_ref(rodata.as_slice()),
            MM_RODATA_START,
        ));
    }
    regions.push(MemoryRegion::new(
        std::ptr::from_mut(stack.as_mut_slice()),
        MM_STACK_START,
    ));
    regions.push(MemoryRegion::new(
        std::ptr::from_mut(heap.as_mut_slice()),
        MM_HEAP_START,
    ));
    if !input_buf.is_empty() {
        regions.push(MemoryRegion::new(
            std::ptr::from_mut(input_buf.as_mut_slice()),
            MM_INPUT_START,
        ));
    }

    // SAFETY: `rodata`, `stack`, `heap`, and `input_buf` stay live and disjoint until `vm` & `ctx` drop.
    let mapping = unsafe { MemoryMapping::new(regions, cfg, SBPFVersion::V3) }
        .map_err(|e| format!("MemoryMapping::new failed: {e}"))?;
    let mut ctx = VmContext {
        remaining: cu,
        mapping,
    };
    let mut frames = vec![CallFrame::default(); cfg.max_call_depth];
    let mut vm = EbpfVm::new(loader.clone(), SBPFVersion::V3, &mut ctx, cfg.stack_size());
    vm.registers[1] = MM_INPUT_START;
    vm.registers[2] = input_buf.len() as u64;

    let mut mode = ExecutionMode::Interpreted;
    let (_used_cu, result) = vm.execute_program(&exe, &mut mode, &mut frames);
    let cu_rem = vm.context().get_remaining();

    let (status, r0): (&str, u64) = match &result {
        ProgramResult::Ok(v) => ("ok", *v),
        ProgramResult::Err(err) => {
            let tag = match err {
                EbpfError::ExceededMaxInstructions => "fault:exceeded_max_instructions",
                EbpfError::DivideByZero | EbpfError::DivideOverflow => "fault:divide_by_zero",
                EbpfError::AccessViolation(..) | EbpfError::StackAccessViolation(..) => {
                    "fault:access_violation"
                }
                EbpfError::CallDepthExceeded => "fault:call_depth_exceeded",
                EbpfError::CallOutsideTextSegment => "fault:call_outside_text",
                EbpfError::ExecutionOverrun => "fault:execution_overrun",
                EbpfError::SyscallError(inner) => match inner.to_string().as_str() {
                    "ComputationalBudgetExceeded" => "fault:computational_budget",
                    "AccessViolation" => "fault:access_violation",
                    _ => "fault:unsupported_or_syscall",
                },
                EbpfError::UnsupportedInstruction | EbpfError::InvalidInstruction => {
                    "fault:unsupported_or_syscall"
                }
                _ => "fault:other",
            };
            (tag, 0)
        }
    };

    drop(vm);
    drop(ctx);

    let out_record = Value::record(vec![
        ("status".into(), Value::Str(status.into())),
        ("r0".into(), Value::Int(BigInt::from(r0))),
        ("cu_rem".into(), Value::Int(BigInt::from(cu_rem))),
        ("mem_out".into(), Value::Bytes(input_buf)),
    ])?;
    Ok(Answer::Ok(out_record))
}

#[derive(Deserialize)]
struct RawRequest {
    op: String,
    theorem: Option<String>,
    value: Value,
}

fn handle_line(loader: &Arc<BuiltinProgram<VmContext>>, line: &str) -> serde_json::Value {
    let req: RawRequest = match serde_json::from_str(line) {
        Ok(req) => req,
        Err(err) => return serde_json::json!({"protocol_error": format!("invalid request: {err}")}),
    };
    match req.op.as_str() {
        "echo" => serde_json::json!({"ok": req.value}),
        "run" => {
            let Some(theorem) = req.theorem.as_deref() else {
                return serde_json::json!({"protocol_error": "missing theorem"});
            };
            let res = match theorem {
                VERIFY_THEOREM => run_verify_v3(loader, &req.value),
                EXEC_THEOREM => run_exec_v3(loader, &req.value),
                other => Err(format!("unknown theorem: {other}")),
            };
            match res {
                Ok(answer) => serde_json::to_value(answer).expect("Answer serializes"),
                Err(why) => serde_json::json!({"protocol_error": why}),
            }
        }
        other => serde_json::json!({"protocol_error": format!("unknown op: {other}")}),
    }
}

fn main() {
    let loader = build_v3_loader().expect("failed to initialize solana-sbpf V3 loader");
    let stdin = io::stdin();
    let mut stdout = io::stdout().lock();
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let reply = handle_line(&loader, trimmed);
        let _ = writeln!(stdout, "{}", serde_json::to_string(&reply).unwrap());
        let _ = stdout.flush();
    }
}

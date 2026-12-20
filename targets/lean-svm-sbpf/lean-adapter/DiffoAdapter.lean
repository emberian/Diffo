import Diffo
import LeanSVM.SBPF.RequisiteVerifier
import LeanSVM.SBPF.V3Machine

set_option autoImplicit false

namespace DiffoLeanSvmAdapter

open Lean Diffo Diffo.MutateGen Diffo.AutoClassify
open LeanSVM.SBPF LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.V3Decode
open LeanSVM.SBPF.RequisiteVerifier LeanSVM.SBPF.V3Machine
open LeanSVM.SBPF.AssembleSound LeanSVM.Compiler.Proofs

def verifyTheoremName : String := "LeanSVM.SBPF.RequisiteVerifier.verifyProgram_size_aligned"
def execTheoremName : String := "LeanSVM.SBPF.V3Machine.v3_agrees_with_raw"

def maxTextBytes : Nat := 2048
def maxRegionBytes : Nat := 4096
def maxCuBudget : Nat := 10000

/-! ## 1. Flat VM Memory & Execution Wrapper over `LeanSVM.SBPF.V3Machine` -/

def initFlatMem (rodata memIn : ByteArray) : UInt64 → UInt8 := fun addr =>
  let a := addr.toNat
  if a < rodata.size then
    rodata.get! a
  else if a ≥ 0x400000000 && a < 0x400000000 + memIn.size then
    memIn.get! (a - 0x400000000)
  else
    0

def extractInputMem (mem : UInt64 → UInt8) (len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    out := out.push (mem (0x400000000 + UInt64.ofNat i))
  return out

def mkInitialV3State (rodata memIn : ByteArray) (cu : Nat) : V3MachineState :=
  let regs : Reg → UInt64 := fun r =>
    if r == Reg.r1 then 0x400000000
    else if r == Reg.r2 then memIn.size.toUInt64
    else if r == Reg.r10 then 0x200001000
    else 0
  let regions := defaultRegions
    0x0 rodata.size
    0x200000000 (64 * 4096)
    0x300000000 4096
    0x400000000 memIn.size
  { pc := 0
    cuRemaining := cu
    regs := regs
    mem := initFlatMem rodata memIn
    host := {}
    frames := []
    rodataBase := 0x0
    textBase := 0x100000000
    regions := regions
    status := .running }

def formatV3Status : V3Status → String × UInt64
  | .halted => ("ok", 0)
  | .fault .exceededMaxInstructions => ("fault:exceeded_max_instructions", 0)
  | .fault .computationalBudgetExceeded => ("fault:computational_budget", 0)
  | .fault .divideByZero => ("fault:divide_by_zero", 0)
  | .fault (.accessViolation ..) => ("fault:access_violation", 0)
  | .fault .callDepthExceeded => ("fault:call_depth_exceeded", 0)
  | .fault (.callOutsideTextSegment ..) => ("fault:call_outside_text", 0)
  | .fault .invalidJumpTarget => ("fault:invalid_jump_target", 0)
  | .fault (.unknownSyscall _) => ("fault:unsupported_or_syscall", 0)
  | .fault (.decodeError _) => ("fault:decode_error", 0)
  | .running => ("running", 0)

/-- Core single-step observable function so `Diffo.MutateGen` can synthesize zero-rebuild
in-binary mutants across V3 arithmetic/jump/endian/memory execution as well as `verifyProgram`. -/
def v3StepWithHelpers (bytes : ByteArray) (vs : V3MachineState) : Option V3MachineState :=
  match vs.status with
  | .halted | .fault _ => none
  | .running =>
    if vs.cuRemaining == 0 then some { vs with status := .fault .exceededMaxInstructions }
    else
      let vs1 := { vs with cuRemaining := vs.cuRemaining - 1 }
      match decodeV3InsnAt bytes vs1.pc with
      | .error err => some { vs1 with status := .fault (.decodeError err) }
      | .ok (insn, adv) => some (v3StepAt bytes vs1 insn adv)

/-! ## 2. Native Single-Binary Multi-Mutant Synthesis (`Diffo.MutateGen`) -/

diffo_synthesize_mutants verifyMutants for LeanSVM.SBPF.RequisiteVerifier.verifyProgram
  unfolding [allowsDstR10, checkRawRegs, checkRegValid, checkRegWritable,
             checkDivImm, checkShiftImm, isTerminatingInsn]
  limit 14

diffo_synthesize_mutants stepMutants for v3StepWithHelpers
  unfolding [v3StepAt, evalJmpCond32, evalEndian]
  limit 14

def allMutantNames : Array String :=
  verifyMutants.names ++ stepMutants.names

def allPlantedJson : Json :=
  mkDispatchPlantedJson allMutantNames 95 100

def selectVerifyFn (mutantId? : Option Nat) : ByteArray → Except VerifyError Unit :=
  match mutantId? with
  | some k =>
    if k ≥ 1 && k ≤ verifyMutants.count then
      verifyMutants.dispatch (some k)
    else
      verifyProgram
  | none => verifyProgram

def runMutatedOrFast (mutantId? : Option Nat) (text : ByteArray) (fuel : Nat)
    (vs0 : V3MachineState) : V3MachineState :=
  match mutantId? with
  | some k =>
    if k > verifyMutants.count && k ≤ verifyMutants.count + stepMutants.count then
      let stepFn := stepMutants.dispatch (some (k - verifyMutants.count))
      stepRunTR (stepFn text) fuel vs0
    else
      v3MachineRun text fuel vs0
  | none => v3MachineRun text fuel vs0

/-! ## 3. Executable Postcondition Checkers (`check_q`) -/

/-- Executable premise check for `v3_agrees_with_raw`:
`∀ k < fuel, v3CoreStepSafe text (v3MachineRun text k vs0)`. -/
def checkAllStepsCoreSafe (text : ByteArray) (fuel : Nat) (vs0 : V3MachineState) : Bool := Id.run do
  let mut vs := vs0
  for _ in [0:fuel] do
    match vs.status with
    | .halted | .fault _ => return true
    | .running =>
      match decodeInsnAt text vs.pc with
      | none => return false
      | some (insn, _) =>
        unless memAccessOk vs insn && decide (insnSyscallCu vs insn < vs.cuRemaining) do
          return false
        match v3MachineStep? text vs with
        | some vs' => vs := vs'
        | none => return true
  return true

/-! ## 4. Unit Handlers (`verify_v3` & `exec_v3`) via `Diffo.Codecs` -/

def mkVerifyHandler (mutantId? : Option Nat) : UnitHandler where
  run v := do
    match expectRecordExact ["text"] v with
    | .error (.typeRejected _) => return rejected "type"
    | .error (.schemaError msg) => throw msg
    | .ok fs =>
      match recordField ByteArray fs "text" with
      | .error (.typeRejected _) => return rejected "type"
      | .error (.schemaError msg) => throw msg
      | .ok code =>
        if code.size > maxTextBytes then
          return rejected "precondition"
        let fn := selectVerifyFn mutantId?
        match fn code with
        | .ok () => return result (.boolean true)
        | .error _ => return result (.text "reject")
  checkQ v obs := do
    match expectRecordExact ["text"] v with
    | .error (.typeRejected _) => return unchecked "outside domain: type"
    | .error (.schemaError msg) => throw msg
    | .ok fs =>
      match recordField ByteArray fs "text" with
      | .error (.typeRejected _) => return unchecked "outside domain: type"
      | .error (.schemaError msg) => throw msg
      | .ok code =>
        -- `verifyProgram_size_aligned`: `verifyProgram bytes = .ok () → bytes.size > 0 ∧ bytes.size % 8 = 0`
        match obs with
        | .ok (.boolean true) =>
          return verdict (decide (code.size > 0 ∧ code.size % 8 = 0))
        | .ok (.text "reject") =>
          return verdict true
        | .ok _ =>
          return verdict false
        | .error _ | .rejected _ =>
          return unchecked "non-value observation"

def mkExecHandler (mutantId? : Option Nat) : UnitHandler where
  run v := do
    match expectRecordExact ["text", "rodata", "mem_in", "cu"] v with
    | .error (.typeRejected _) => return rejected "type"
    | .error (.schemaError msg) => throw msg
    | .ok fs =>
      let decoded : WireDecode (ByteArray × ByteArray × ByteArray × UInt64) := do
        return (← recordField ByteArray fs "text",
                ← recordField ByteArray fs "rodata",
                ← recordField ByteArray fs "mem_in",
                ← recordField UInt64 fs "cu")
      match decoded with
      | .error (.typeRejected _) => return rejected "type"
      | .error (.schemaError msg) => throw msg
      | .ok (code, rodata, memIn, cu64) =>
        let cu := cu64.toNat
        if code.size > maxTextBytes || rodata.size > maxRegionBytes ||
           memIn.size > maxRegionBytes || cu > maxCuBudget then
          return rejected "precondition"
        let verifyFn := selectVerifyFn mutantId?
        match verifyFn code with
        | .error _ => return rejected "precondition"
        | .ok () =>
          let vs0 := mkInitialV3State rodata memIn cu
          let sEnd := runMutatedOrFast mutantId? code (cu + 2) vs0
          let (statusStr, _) := formatV3Status sEnd.status
          let r0Val : UInt64 :=
            match sEnd.status with
            | .halted => sEnd.regs Reg.r0
            | _ => 0
          let memOut := extractInputMem sEnd.mem memIn.size
          return result (mkRecord [
            kv "status" statusStr,
            kv "r0" r0Val,
            kv "cu_rem" sEnd.cuRemaining,
            kv "mem_out" memOut
          ])
  checkQ v obs := do
    match expectRecordExact ["text", "rodata", "mem_in", "cu"] v with
    | .error (.typeRejected _) => return unchecked "outside domain: type"
    | .error (.schemaError msg) => throw msg
    | .ok fs =>
      let decoded : WireDecode (ByteArray × ByteArray × ByteArray × UInt64) := do
        return (← recordField ByteArray fs "text",
                ← recordField ByteArray fs "rodata",
                ← recordField ByteArray fs "mem_in",
                ← recordField UInt64 fs "cu")
      match decoded with
      | .error (.typeRejected _) => return unchecked "outside domain: type"
      | .error (.schemaError msg) => throw msg
      | .ok (code, rodata, memIn, cu64) =>
        let cu := cu64.toNat
        match (selectVerifyFn mutantId?) code with
        | .error _ => return unchecked "outside domain: precondition"
        | .ok () =>
          let vs0 := mkInitialV3State rodata memIn cu
          let fuel := cu + 2
          unless checkAllStepsCoreSafe code fuel vs0 do
            return unchecked "outside theorem domain: v3CoreStepSafe fails"
          let rawEnd := rawMachineRun code rodata fuel vs0.toMachineState
          let expectedMem := extractInputMem rawEnd.mem memIn.size
          match obs with
          | .ok outVal =>
            match expectRecordExact ["status", "r0", "cu_rem", "mem_out"] outVal with
            | .error _ => return verdict false
            | .ok outFs =>
              let parsedOut : WireDecode (String × UInt64 × UInt64 × ByteArray) := do
                return (← recordField String outFs "status",
                        ← recordField UInt64 outFs "r0",
                        ← recordField UInt64 outFs "cu_rem",
                        ← recordField ByteArray outFs "mem_out")
              match parsedOut with
              | .error _ => return verdict false
              | .ok (obsStatus, obsR0, _obsCuRem, obsMem) =>
                let holds : Bool :=
                  match rawEnd.status with
                  | .halted =>
                    obsStatus == "ok" && obsR0 == rawEnd.regs Reg.r0 && obsMem.data == expectedMem.data
                  | .trapped =>
                    obsStatus.startsWith "fault:" && obsMem.data == expectedMem.data
                  | .running =>
                    obsStatus == "running"
                return verdict holds
          | _ => return unchecked "non-value observation"

def buildUnits (mutantId? : Option Nat) : List (String × UnitHandler) := [
  (verifyTheoremName, mkVerifyHandler mutantId?),
  (execTheoremName, mkExecHandler mutantId?)
]

/-! ## 5. Compile-Time `.olean` 5-Reason & Shadow-Copy Report (`Diffo.AutoClassify`) -/

open Lean Meta Elab Command in
elab "diffo_embed_lean_svm_autoclassify " id:ident : command => do
  let base := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let verifyTooWeak ← classifyInEnvironment
      { testedDef := ``LeanSVM.SBPF.RequisiteVerifier.verifyProgram
        cell := "accepted_covered"
        qRow := "holds" }
      (some `LeanSVM)
    let verifyLeavesOut ← classifyInEnvironment
      { testedDef := ``LeanSVM.SBPF.RequisiteVerifier.verifyProgram
        cell := "accepted_covered"
        qRow := "holds"
        preconditionsHoldOnModel? := some false }
      (some `LeanSVM)
    let v3decodeUnrep ← classifyInEnvironment
      { testedDef := ``LeanSVM.SBPF.V3Decode.decodeV3InsnAt
        cell := "accepted_excluded"
        qRow := "excluded"
        leanRejectionKind? := some "type" }
      (some `LeanSVM)
    let execTooWeak ← classifyInEnvironment
      { testedDef := ``LeanSVM.SBPF.V3Machine.v3MachineRun
        cell := "accepted_covered"
        qRow := "holds" }
      (some `LeanSVM)
    let execFalseOrig ← classifyInEnvironment
      { testedDef := ``LeanSVM.SBPF.V3Machine.v3MachineRun
        cell := "accepted_covered"
        qRow := "fails" }
      (some `LeanSVM)
    let execLeavesOut ← classifyInEnvironment
      { testedDef := ``LeanSVM.SBPF.V3Machine.v3MachineRun
        cell := "accepted_excluded"
        qRow := "excluded"
        leanRejectionKind? := some "precondition" }
      (some `LeanSVM)
    let stepShadow ← classifyInEnvironment
      { testedDef := ``LeanSVM.SBPF.V3Machine.v3StepCore
        cell := "accepted_covered"
        qRow := "holds" }
      (some `LeanSVM)
    let bundle := Json.mkObj [
      ("verify_overaccept_jcc_r10", toJson verifyTooWeak),
      ("verify_overreject_falloff_and_call", toJson verifyLeavesOut),
      ("decode_lddw_slot2_nonzero", toJson v3decodeUnrep),
      ("exec_unknown_syscall_cu_projection", toJson execTooWeak),
      ("exec_memset_rodata_bypass", toJson execFalseOrig),
      ("exec_verifier_gate_exclusion", toJson execLeavesOut),
      ("v3StepCore_shadow_analysis", toJson stepShadow)
    ]
    let strExpr := mkStrLit bundle.pretty
    addAndCompile (.defnDecl {
      name := base
      levelParams := []
      type := mkConst ``String
      value := strExpr
      hints := .abbrev
      safety := .safe
    })

set_option maxHeartbeats 4000000 in
diffo_embed_lean_svm_autoclassify autoClassifyReportJson

end DiffoLeanSvmAdapter

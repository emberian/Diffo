#!/usr/bin/env python3
"""
Seeded & fuzz input generator for `targets/lean-svm-sbpf/` (`verify_v3` and `exec_v3`).

Produces crisp boundary seeds and deterministic random sBPF v3 bytecode programs
covering ALU64/32, ENDIAN (`le`/`be` 16/32/64), NEG64/32, JMP64/JMP32 (including
`dst = r10`), 2-slot `LDDW` (including nonzero `dst`/`src`/`off` in slot 2),
`CALL_IMM` (local PC-relative calls, valid syscalls, and unregistered static
syscall hashes), `CALL_REG`, non-jump final instructions (fall-off-end), and
region-bounded memory loads/stores/syscalls.
"""

import json
import random
import struct
import sys

MAX_GEN_TEXT_BYTES = 256
MAX_GEN_RODATA_BYTES = 64
MAX_GEN_MEM_BYTES = 64
MAX_GEN_CU = 500

VERIFY_BUDGET_ID = "text_size_budget"
EXEC_BUDGET_ID = "vm_exec_budget"

# Known Solana sBPF v3 Murmur3-32 static syscall hashes
HASH_ABORT = 0xB6FC1A11
HASH_SOL_LOG_64 = 0x5C2A3178
HASH_SOL_LOG_CU = 0x52BA5096
HASH_SOL_MEMSET = 0x3770FB22
HASH_SOL_MEMCPY = 0x717CC4A3
HASH_UNKNOWN_A = 0xDEADBEEF
HASH_UNKNOWN_B = 0x1337C0DE

ALU_BASES = [0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x90, 0xA0, 0xB0, 0xC0]
JMP_BASES = [0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0xA0, 0xB0, 0xC0, 0xD0]
LDX_OPCS = [0x71, 0x69, 0x61, 0x79]
STX_OPCS = [0x73, 0x6B, 0x63, 0x7B]
ST_IMM_OPCS = [0x72, 0x6A, 0x62, 0x7A]


def word(opc: int, dst: int = 0, src: int = 0, off: int = 0, imm: int = 0) -> bytes:
    regs = ((src & 0x0F) << 4) | (dst & 0x0F)
    return struct.pack("<BBhI", opc & 0xFF, regs, off, imm & 0xFFFFFFFF)


def lddw(dst: int, imm64: int, s2_opc: int = 0, s2_dst: int = 0, s2_src: int = 0, s2_off: int = 0) -> bytes:
    lo = imm64 & 0xFFFFFFFF
    hi = (imm64 >> 32) & 0xFFFFFFFF
    return word(0x18, dst, 0, 0, lo) + word(s2_opc, s2_dst, s2_src, s2_off, hi)


EXIT = word(0x95, 0, 0, 0, 0)


def pack_verify(code: bytes) -> dict:
    return {"record": {"text": {"bytes": code.hex()}}}


def pack_exec(code: bytes, rodata: bytes = b"", mem_in: bytes = b"", cu: int = 20) -> dict:
    return {
        "record": {
            "text": {"bytes": code.hex()},
            "rodata": {"bytes": rodata.hex()},
            "mem_in": {"bytes": mem_in.hex()},
            "cu": {"int": str(cu)},
        }
    }


def _hex_bytes(val: dict) -> bytes:
    if not isinstance(val, dict) or list(val.keys()) != ["bytes"]:
        raise ValueError("expected bytes tag")
    raw = val["bytes"]
    if not isinstance(raw, str) or len(raw) % 2 != 0 or raw != raw.lower():
        raise ValueError("invalid hex bytes")
    return bytes.fromhex(raw)


def _dec_int(val: dict) -> int:
    if not isinstance(val, dict) or list(val.keys()) != ["int"]:
        raise ValueError("expected int tag")
    s = val["int"]
    if not isinstance(s, str):
        raise ValueError("expected int string")
    n = int(s)
    if str(n) != s:
        raise ValueError("non-canonical int")
    return n


def check_verify_budget(value: dict) -> bool:
    try:
        rec = value["record"]
        if set(rec.keys()) != {"text"}:
            return False
        code = _hex_bytes(rec["text"])
        return len(code) <= MAX_GEN_TEXT_BYTES
    except Exception:
        return False


def check_exec_budget(value: dict) -> bool:
    try:
        rec = value["record"]
        if set(rec.keys()) != {"text", "rodata", "mem_in", "cu"}:
            return False
        code = _hex_bytes(rec["text"])
        rodata = _hex_bytes(rec["rodata"])
        mem_in = _hex_bytes(rec["mem_in"])
        cu = _dec_int(rec["cu"])
        return (
            len(code) <= MAX_GEN_TEXT_BYTES
            and len(rodata) <= MAX_GEN_RODATA_BYTES
            and len(mem_in) <= MAX_GEN_MEM_BYTES
            and 0 <= cu <= MAX_GEN_CU
        )
    except Exception:
        return False


# ---------------------------------------------------------------------------
# Crisp boundary seeds
# ---------------------------------------------------------------------------

VERIFY_SEEDS_BYTES = [
    # 1. Valid baseline V3 instructions
    EXIT,
    word(0xB4, 0, 0, 0, 0xBEE) + EXIT,
    word(0xB7, 1, 0, 0, (-5) & 0xFFFFFFFF) + word(0x84, 1) + word(0x16, 1, 0, 1, 5) + word(0xB7, 0, 0, 0, 99) + EXIT,
    word(0xB7, 1, 0, 0, 0x12345678) + word(0xDC, 1, 0, 0, 32) + word(0xD4, 1, 0, 0, 16) + EXIT,
    lddw(0, 0x1122334455667788) + EXIT,
    word(0x7B, 10, 1, -8, 0) + word(0x79, 0, 10, -8, 0) + EXIT,
    word(0x85, 0, 1, 0, 1) + EXIT + word(0xB7, 0, 0, 0, 42) + EXIT,
    word(0x8D, 3, 0, 0, 0) + EXIT,
    # 2. Classic verifier rejections (both sides reject)
    b"",
    b"\x01\x02\x03",
    word(0x18, 0, 0, 0, 42),
    word(0xB7, 10, 0, 0, 1) + EXIT,
    word(0x0F, 1, 11, 0, 0) + EXIT,
    word(0x37, 0, 0, 0, 0) + EXIT,
    word(0x94, 0, 0, 0, 0) + EXIT,
    word(0x64, 0, 0, 0, 32) + EXIT,
    word(0xC7, 0, 0, 0, (-1) & 0xFFFFFFFF) + EXIT,
    word(0xDC, 1, 0, 0, 24) + EXIT,
    word(0x05, 0, 0, 5, 0) + EXIT,
    lddw(1, 0x1020304050607080) + word(0x16, 1, 0, -2, 0) + EXIT,
    # 3. Sharp V3 spec boundary probes:
    # (a) JMP64 and JMP32 with dst = r10
    word(0x15, 10, 0, 0, 0) + EXIT,
    word(0x56, 10, 0, 0, 0) + EXIT,
    word(0x1D, 10, 1, 0, 0) + EXIT,
    # (b) LDDW with nonzero dst/src/off in slot 2 (opc == 0)
    lddw(0, 42, s2_opc=0, s2_dst=1, s2_src=0, s2_off=0) + EXIT,
    lddw(0, 42, s2_opc=0, s2_dst=0, s2_src=0, s2_off=1) + EXIT,
    # (c) Non-jump final instruction / fall-off-end
    word(0xB7, 0, 0, 0, 1),
    # (d) CALL_IMM local OOB, CALL_IMM into middle of LDDW, CALL_IMM with src = 2
    word(0x85, 0, 1, 0, 5) + EXIT,
    word(0x85, 0, 1, 0, 1) + lddw(0, 0x1122334455667788) + EXIT,
    word(0x85, 0, 2, 0, 0) + EXIT,
    # (e) Unknown static syscall hash
    word(0x85, 0, 0, 0, HASH_UNKNOWN_A) + EXIT,
]

EXEC_SEEDS = [
    # Valid ALU64/32 + ENDIAN + NEG32 + JMP32 + CALL_REG + memory read/write
    pack_exec(EXIT, b"", b"", 5),
    pack_exec(word(0xB7, 0, 0, 0, 42) + EXIT, b"", b"", 10),
    pack_exec(
        word(0xB7, 1, 0, 0, (-5) & 0xFFFFFFFF)
        + word(0x84, 1)
        + word(0xB7, 2, 0, 0, 0x12345678)
        + word(0xDC, 2, 0, 0, 32)
        + word(0x0F, 1, 2)
        + word(0xBF, 0, 1)
        + EXIT,
        b"",
        b"",
        20,
    ),
    # Memory write to mem_in (r1 = 0x4_0000_0000, r2 = len(mem_in))
    pack_exec(
        word(0x7B, 1, 2, 0, 0)
        + word(0x62, 1, 0, 8, 0xCAFEBABE)
        + word(0x79, 0, 1, 0, 0)
        + EXIT,
        b"",
        b"\x00" * 16,
        20,
    ),
    # Valid sol_memset_ on writable mem_in (r1 = 0x4_0000_0000)
    pack_exec(
        word(0xB7, 2, 0, 0, 0x5A)
        + word(0xB7, 3, 0, 0, 8)
        + word(0x85, 0, 0, 0, HASH_SOL_MEMSET)
        + word(0x79, 0, 1, 0, 0)
        + EXIT,
        b"",
        b"\x00" * 8,
        50,
    ),
    # Agreeing runtime faults: DivideByZero, AccessViolation on direct store to rodata, CU exhaustion
    pack_exec(word(0xB7, 3, 0, 0, 0) + word(0x3F, 0, 3, 0, 0) + EXIT, b"", b"", 10),
    pack_exec(word(0xB7, 3, 0, 0, 0) + word(0x7A, 3, 0, 0, 7) + EXIT, b"\x11" * 16, b"", 10),
    pack_exec(word(0x05, 0, 0, -1, 0), b"", b"", 5),
    # Sharp boundary probes:
    # 1. Unknown static syscall hash at cu = 50 (<= 100) and cu = 200 (> 100)
    pack_exec(word(0x85, 0, 0, 0, HASH_UNKNOWN_A) + EXIT, b"", b"", 50),
    pack_exec(word(0x85, 0, 0, 0, HASH_UNKNOWN_A) + EXIT, b"", b"", 200),
    # 2. sol_memset_ writing into read-only .rodata (dst = 0x8 inside 16-byte rodata!)
    pack_exec(
        word(0xB7, 1, 0, 0, 8)
        + word(0xB7, 2, 0, 0, 0xAA)
        + word(0xB7, 3, 0, 0, 8)
        + word(0x85, 0, 0, 0, HASH_SOL_MEMSET)
        + word(0xB7, 4, 0, 0, 8)
        + word(0x79, 0, 4, 0, 0)
        + EXIT,
        b"\x00" * 16,
        b"",
        200,
    ),
    # 3. LDDW with nonzero slot-2 offset (accepted by solana-sbpf, excluded by Lean verifyProgram)
    pack_exec(lddw(0, 0x1234, s2_off=1) + EXIT, b"", b"", 10),
    # 4. Non-jump final instruction (accepted by solana-sbpf, excluded by Lean verifyProgram)
    pack_exec(word(0xB7, 0, 0, 0, 7), b"", b"", 10),
    # 5. JMP64 with dst = r10 (rejected by solana-sbpf setup, covered by Lean verifyProgram)
    pack_exec(word(0x15, 10, 0, 0, 0) + EXIT, b"", b"", 10),
]


# ---------------------------------------------------------------------------
# Seeded Random sBPF v3 Program Generator
# ---------------------------------------------------------------------------

def gen_random_program(rng: random.Random) -> bytes:
    mode = rng.random()
    # 6% raw byte-level edge cases (empty, unaligned, random raw words)
    if mode < 0.06:
        length = rng.choice([0, 3, 7, 8, 15, 16, 24])
        return bytes(rng.getrandbits(8) for _ in range(length))

    num_insns = rng.randint(1, 8)
    # Pre-plan instruction slot starts so jumps land cleanly on valid slot boundaries
    kinds = []
    slot = 0
    slot_starts = []
    for i in range(num_insns):
        slot_starts.append(slot)
        is_last = i == num_insns - 1
        if is_last:
            k = rng.choices(["exit", "ja_self", "falloff_mov"], weights=[82, 8, 10])[0]
            kinds.append((slot, k, 1))
            slot += 1
        else:
            k = rng.choices(
                [
                    "alu64_imm",
                    "alu64_reg",
                    "alu32_imm",
                    "alu32_reg",
                    "endian",
                    "neg",
                    "lddw",
                    "jmp64",
                    "jmp32",
                    "mem_ldx",
                    "mem_stx",
                    "mem_stimm",
                    "call_imm",
                    "call_reg",
                ],
                weights=[18, 14, 14, 12, 8, 5, 8, 10, 10, 8, 8, 6, 8, 3],
            )[0]
            adv = 2 if k == "lddw" else 1
            kinds.append((slot, k, adv))
            slot += adv

    total_slots = slot
    valid_targets = set(slot_starts)
    chunks = []

    for cur_slot, k, adv in kinds:
        if k == "exit":
            chunks.append(EXIT)
        elif k == "ja_self":
            # Forward jump to end or self-loop (bounded by CU)
            off = (total_slots - 1) - (cur_slot + 1)
            chunks.append(word(0x05, 0, 0, off, 0))
        elif k == "falloff_mov":
            chunks.append(word(0xB7, 0, 0, 0, rng.randint(0, 100)))
        elif k in ("alu64_imm", "alu32_imm"):
            is64 = k == "alu64_imm"
            base = rng.choice(ALU_BASES)
            opc = base | (0x07 if is64 else 0x04)
            dst = 10 if rng.random() < 0.03 else rng.randint(0, 9)
            if base in (0x60, 0x70, 0xC0):
                limit = 64 if is64 else 32
                imm = rng.randint(0, limit - 1) if rng.random() < 0.92 else rng.choice([-1, limit])
            elif base in (0x30, 0x90):
                imm = rng.choice([1, 2, 3, 5, 7, -1, 0x100]) if rng.random() < 0.94 else 0
            else:
                imm = rng.choice([0, 1, -1, 7, 42, 0x7FFFFFFF, -0x80000000, rng.randint(-1000, 1000)])
            chunks.append(word(opc, dst, 0, 0, imm))
        elif k in ("alu64_reg", "alu32_reg"):
            is64 = k == "alu64_reg"
            base = rng.choice(ALU_BASES)
            opc = base | (0x0F if is64 else 0x0C)
            dst = rng.randint(0, 9)
            src = 11 if rng.random() < 0.02 else rng.randint(0, 10)
            chunks.append(word(opc, dst, src, 0, 0))
        elif k == "endian":
            opc = rng.choice([0xD4, 0xDC])
            dst = rng.randint(0, 9)
            width = rng.choice([16, 32, 64]) if rng.random() < 0.95 else 24
            chunks.append(word(opc, dst, 0, 0, width))
        elif k == "neg":
            opc = rng.choice([0x84, 0x87])
            chunks.append(word(opc, rng.randint(0, 9), 0, 0, 0))
        elif k == "lddw":
            dst = rng.randint(0, 9)
            imm64 = rng.choice([0, 1, 8, 0x100000000, 0x200000FF8, 0x400000000, rng.getrandbits(64)])
            if rng.random() < 0.08:
                # Exercise nonzero slot-2 dst/src/off
                chunks.append(lddw(dst, imm64, s2_opc=0, s2_dst=rng.randint(0, 2), s2_off=rng.choice([0, 1])))
            else:
                chunks.append(lddw(dst, imm64))
        elif k in ("jmp64", "jmp32"):
            is64 = k == "jmp64"
            is_reg = rng.random() < 0.5
            base = rng.choice(JMP_BASES)
            if is64:
                opc = base | (0x0D if is_reg else 0x05)
            else:
                opc = base | (0x0E if is_reg else 0x06)
            # 6% chance of dst = r10 to exercise read-only r10 jump boundary
            dst = 10 if rng.random() < 0.06 else rng.randint(0, 9)
            src = rng.randint(0, 10) if is_reg else 0
            # Pick forward instruction-start target to avoid accidental infinite loops most of the time
            fwd = [t for t in valid_targets if t >= cur_slot + 1]
            tgt = rng.choice(fwd) if fwd else (cur_slot + 1)
            off = tgt - (cur_slot + 1)
            imm = 0 if is_reg else rng.choice([0, 1, -1, 5, 42])
            chunks.append(word(opc, dst, src, off, imm))
        elif k == "mem_ldx":
            opc = rng.choice(LDX_OPCS)
            dst = rng.randint(0, 9)
            # Prefer r1 (input), r10 (stack), or r0..r4
            base_reg = rng.choices([1, 10, rng.randint(0, 5)], weights=[45, 35, 20])[0]
            off = rng.choice([-16, -8, -4, 0, 0, 4, 8]) if base_reg == 10 else rng.choice([0, 4, 8, 16])
            chunks.append(word(opc, dst, base_reg, off, 0))
        elif k == "mem_stx":
            opc = rng.choice(STX_OPCS)
            base_reg = rng.choices([1, 10, rng.randint(0, 5)], weights=[45, 40, 15])[0]
            src = rng.randint(0, 10)
            off = rng.choice([-16, -8, -4]) if base_reg == 10 else rng.choice([0, 4, 8])
            chunks.append(word(opc, base_reg, src, off, 0))
        elif k == "mem_stimm":
            opc = rng.choice(ST_IMM_OPCS)
            base_reg = rng.choices([1, 10, rng.randint(0, 4)], weights=[45, 40, 15])[0]
            off = rng.choice([-16, -8, -4]) if base_reg == 10 else rng.choice([0, 4, 8])
            chunks.append(word(opc, base_reg, 0, off, rng.randint(-100, 100)))
        elif k == "call_imm":
            sub = rng.random()
            if sub < 0.45:
                # Forward internal call
                fwd = [t for t in valid_targets if t > cur_slot + 1]
                tgt = rng.choice(fwd) if fwd else (total_slots - 1)
                dlt = tgt - (cur_slot + 1)
                chunks.append(word(0x85, 0, 1, 0, dlt))
            elif sub < 0.80:
                # Registered static syscall
                h = rng.choice([HASH_SOL_LOG_64, HASH_SOL_LOG_CU, HASH_SOL_MEMSET, HASH_SOL_MEMCPY, HASH_ABORT])
                chunks.append(word(0x85, 0, 0, 0, h))
            elif sub < 0.94:
                # Unregistered static syscall hash
                chunks.append(word(0x85, 0, 0, 0, rng.choice([HASH_UNKNOWN_A, HASH_UNKNOWN_B])))
            else:
                # OOB local call or src=2
                chunks.append(word(0x85, 0, rng.choice([1, 2]), 0, 99))
        elif k == "call_reg":
            chunks.append(word(0x8D, rng.randint(0, 9), 0, 0, 0))

    prog = b"".join(chunks)
    return prog[:MAX_GEN_TEXT_BYTES]


def gen_random_exec(rng: random.Random) -> dict:
    prog = gen_random_program(rng)
    ro_len = rng.choice([0, 0, 8, 16, 32])
    mem_len = rng.choice([0, 8, 16, 32])
    rodata = bytes(rng.getrandbits(8) for _ in range(ro_len))
    mem_in = bytes(rng.getrandbits(8) for _ in range(mem_len))
    cu = rng.choice([0, 1, 2, 5, 15, 30, 50, 120, 250])
    return pack_exec(prog, rodata, mem_in, cu)


def fuzz_sample(unit: str, raw: bytes):
    if unit == "verify_v3":
        return pack_verify(raw[:MAX_GEN_TEXT_BYTES])
    if len(raw) < 4:
        return None
    cu = int.from_bytes(raw[:2], "little") % (MAX_GEN_CU + 1)
    ro_len = min(raw[2] % 33, MAX_GEN_RODATA_BYTES)
    mem_len = min(raw[3] % 33, MAX_GEN_MEM_BYTES)
    rest = raw[4:]
    rodata = rest[:ro_len].ljust(ro_len, b"\x00")
    rest = rest[ro_len:]
    mem_in = rest[:mem_len].ljust(mem_len, b"\x00")
    text = rest[mem_len : mem_len + MAX_GEN_TEXT_BYTES]
    return pack_exec(text, rodata, mem_in, cu)


def handle_request(req: dict) -> dict:
    op = req.get("op")
    unit = req.get("unit")
    if unit not in ("verify_v3", "exec_v3"):
        return {"protocol_error": f"unknown or missing unit: {unit!r}"}

    if op == "describe":
        if unit == "verify_v3":
            return {
                "restrictions": [
                    {
                        "id": VERIFY_BUDGET_ID,
                        "kind": "budget",
                        "source": "generator.py:MAX_GEN_TEXT_BYTES",
                    }
                ],
                "domain": "sbpf_v3_bytecode",
            }
        return {
            "restrictions": [
                {
                    "id": EXEC_BUDGET_ID,
                    "kind": "budget",
                    "source": "generator.py:check_exec_budget",
                }
            ],
            "domain": "sbpf_v3_vm_execution",
        }

    if op == "seeds":
        if unit == "verify_v3":
            return {"samples": [pack_verify(b) for b in VERIFY_SEEDS_BYTES]}
        return {"samples": EXEC_SEEDS}

    if op == "generate":
        rng = random.Random(req["seed"])
        count = int(req["count"])
        if unit == "verify_v3":
            return {"samples": [pack_verify(gen_random_program(rng)) for _ in range(count)]}
        return {"samples": [gen_random_exec(rng) for _ in range(count)]}

    if op == "check":
        val = req["value"]
        if unit == "verify_v3":
            return {"holds": {VERIFY_BUDGET_ID: check_verify_budget(val)}}
        return {"holds": {EXEC_BUDGET_ID: check_exec_budget(val)}}

    if op == "violate":
        restr = req.get("restriction")
        if unit == "verify_v3" and restr == VERIFY_BUDGET_ID:
            return {"samples": [pack_verify(EXIT * ((MAX_GEN_TEXT_BYTES // 8) + 1))]}
        if unit == "exec_v3" and restr == EXEC_BUDGET_ID:
            return {"samples": [pack_exec(EXIT, b"", b"", MAX_GEN_CU + 1)]}
        return {"protocol_error": f"unknown restriction {restr!r} for {unit}"}

    if op == "fuzz":
        hex_data = req.get("data", "")
        if not isinstance(hex_data, str) or len(hex_data) % 2 != 0 or hex_data != hex_data.lower():
            return {"protocol_error": "fuzz requires lowercase hexadecimal data"}
        raw = bytes.fromhex(hex_data)
        sample = fuzz_sample(unit, raw)
        if sample is None:
            return {"protocol_error": f"no sample for {unit} in {len(raw)} bytes"}
        return {"sample": sample}

    return {"protocol_error": f"unknown op: {op!r}"}


def main() -> None:
    for line in sys.stdin:
        trimmed = line.strip()
        if not trimmed:
            continue
        try:
            req = json.loads(trimmed)
            resp = handle_request(req)
        except Exception as exc:
            resp = {"protocol_error": str(exc)}
        print(json.dumps(resp), flush=True)


if __name__ == "__main__":
    main()

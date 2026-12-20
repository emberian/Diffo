import Diffo.TraceAdapter
import LeanSVM.Verify.World

namespace AccountTrace

open Diffo LeanSVM LeanSVM.Verify

def accountKey : Pubkey := ⟨42, 0, 0, 1⟩
def program (tag : UInt8) : Pubkey := ⟨tag.toUInt64, 0, 0, 0⟩

-- One 170-byte account. The plain zeroed variant supports owner reassignment.
def initial (raw : Value) : WireDecode Chain := do
  let fs ← expectRecordExact ["balance", "token"] raw
  let amount ← recordField UInt64 fs "balance"
  let token ← recordField Bool fs "token"
  let data := ByteArray.mk <| (Array.range 170).map fun i =>
    if 64 ≤ i && i < 72 then u64Byte amount (i - 64)
    else if !token then 0
    else match i with
      | 0 => 11
      | 32 => 12
      | 108 => 1
      | 165 => 2 -- Account
      | 166 => 7 -- ImmutableOwner TLV, length 0
      | _ => 0
  return {
    accts := fun k => if k == accountKey then
      some { key := k, owner := program 1, lamports := 10000000, data } else none
    keysConsistent := by
      intro k a h
      split at h <;> cases h
      rfl
  }

inductive Kind where
  | read | assign | credit | readonly | stage
  deriving BEq

structure Op where
  kind : Kind
  caller : UInt8
  amount : UInt64

instance : FromWire Op where
  fromWire v := do
    let fs ← expectRecordExact ["kind", "program", "amount"] v
    let kind ← match ← recordField String fs "kind" with
      | "read" => pure Kind.read
      | "assign" => pure Kind.assign
      | "credit" => pure Kind.credit
      | "readonly" => pure Kind.readonly
      | "stage" => pure Kind.stage
      | _ => throw (.typeRejected "unknown account operation")
    return ⟨kind, ← recordField UInt8 fs "program", ← recordField UInt64 fs "amount"⟩

def balance (c : Chain) := (c.acctOrEmpty accountKey).splAmount

def fits (c : Chain) (o : Op) : Bool :=
  decide ((balance c).toNat + o.amount.toNat < 2^64)

def owned (c : Chain) (o : Op) := (c.acctOrEmpty accountKey).owner == program o.caller

def admit (c : Chain) (o : Op) : Bool :=
  if o.kind == .credit && owned c o then fits c o else true

-- The read claim checks the amount. The exact comparison also observes
-- ownership and all bytes, including the extension and the token authority.
def post (c : Chain) (o : Op) (obs : Observation) : Bool :=
  match o.kind, obs with
  | .read, .ok (.tuple [.integer n, _, _]) => n == (balance c).toNat
  | .read, _ => false
  | .credit, .ok (.text "Overflow") => false
  | _, _ => true

-- Materialize the live account once. Otherwise every byte read by
-- serializeTx recomputes the previous writeback through Chain.accts.
@[noinline] def cached (c : Chain) (a : Option ChainAcct) (h : c.accts accountKey = a) : Chain :=
  { c with
    accts := fun k => if k = accountKey then a else c.accts k
    keysConsistent := by
      intro k b hb
      apply c.keysConsistent k b
      split at hb
      · subst k
        exact h.trans hb
      · exact hb }

theorem cached_eq (c : Chain) : cached c (c.accts accountKey) rfl = c := by
  have he : (fun k => if k = accountKey then c.accts accountKey else c.accts k) = c.accts := by
    funext k
    split <;> simp_all
  unfold cached
  simp only [he]

def commit (c : Chain) (o : Op) (writable : Bool) (body : AccountView → SolanaM Unit) : Chain :=
  let next := executeChainTxn c (program o.caller) (fun p => body (Input.firstAccount p))
    [⟨accountKey, writable⟩] [] ByteArray.empty
  cached next (next.accts accountKey) rfl

def write (o : Op) (dropExtension : Bool) (acc : AccountView) : SolanaM Unit := do
  let amount ← AccountView.readDataU64 acc 64
  AccountView.writeDataU64 acc 64 (amount + o.amount)
  if dropExtension then rawStoreU8 (AccountView.dataPtr acc + 166) 0

-- Mutants perturb state updates, ownership or admission. Zero is the model.
def step (mutant : Nat) (p : Chain × Op) : Chain × Observation :=
  let (c, o) := p
  let a := c.acctOrEmpty accountKey
  match o.kind with
  | .read =>
    (c, .ok (.tuple [toWire a.splAmount, toWire a.owner.w0, .bytes a.data]))
  | .assign =>
    if owned c o && a.data.data.all (· == 0) then
      let next := commit c o true (fun acc => rawStoreU64 (AccountView.ownerPtr acc) 2)
      (if mutant == 4 then c else next, .ok (.text "ok"))
    else (c, .ok (.text "ModifiedProgramId"))
  | .credit =>
    if owned c o || mutant == 3 then
      if fits c o then
        let next := commit c o true (write o (mutant == 5))
        (if mutant == 1 then c else next, .ok (.text "ok"))
      else (c, .ok (.text "Overflow"))
    else (c, .ok (.text "ExternalAccountDataModified"))
  | .readonly =>
    let s := serializeTx c [⟨accountKey, false⟩] [] ByteArray.empty (program o.caller)
    match requireWritable (Input.firstAccount ACC_MEM_LO) Err.invalidAccountData s with
    | .err _ _ => (c, .ok (.text "ReadonlyDataModified"))
    | .ok _ _ => (c, .ok (.text "ok"))
  | .stage =>
    -- Deliberately dirty a read-only serialized slot. Test what commitTx
    -- preserves by observing the next read, independent of the guard above.
    (commit c o (mutant == 2) (write o false), .ok .nilValue)

theorem step_spec (c : Chain) (o : Op) (h : admit c o = true) :
    post c o (step 0 (c, o)).2 = true := by
  obtain ⟨kind, caller, amount⟩ := o
  cases kind with
  | read => simp [step, post, toWire, balance]
  | credit =>
    cases ho : owned c ⟨.credit, caller, amount⟩ <;>
      simp [admit, step, ho, post] at h ⊢
    rcases h with h | h
    · contradiction
    rw [ite_eq_left h]
    rfl
  | assign =>
    simp only [step]
    split <;> rfl
  | readonly =>
    simp only [step]
    split <;> rfl
  | stage => rfl

def machine (mutant : Nat) : TraceAdapter Chain Op where
  initial := initial
  step := step mutant
  admit := fun c o => if mutant == 6 then true else admit c o
  check := some post

end AccountTrace

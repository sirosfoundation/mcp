-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateRangePair
import DeviceBinding.ScalarPluginTranscript

namespace DeviceBinding.AcceptedTranscript

open Socket Star ScalarPluginTranscript

private def dateRangeId : PluginField := ⟨octets "date-range/1".toUTF8, by decide⟩

/-- The selected DATE attribute contributes one signed message. Its packed bounds
    are checked before the presentation verifier is run. -/
structure DateRangePortConfig (coreCount : Nat) where
  context : ScalarPluginContext
  position : Fin coreCount
  lo : Nat
  hi : Nat
  interval : lo < hi
  bounds : hi < 2 ^ 32

structure DateRangePortStatement where
  commitment : BlsG1
  digest : BindingDigest
  nonce : PluginNonce

structure DateRangePortFirst (n : Nat) where
  digits : Fin n → BlsG1
  first : Fin n → BlsG1
  second : Fin n → BlsG1

namespace DateRangePortConfig

variable {coreCount : Nat} (cfg : DateRangePortConfig coreCount)

def wire : List Nat := [cfg.position.val]

def digitCount : Nat := (Agm.Range.bases (cfg.hi - cfg.lo)).length

theorem digitCount_le : cfg.digitCount ≤ 32 := by
  have h : Nat.size (cfg.hi - cfg.lo) ≤ 32 := Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt cfg.bounds)
  simp only [digitCount, Agm.Range.bases, List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil] at *
  omega

/-- A packed integer in the verifier interval has the same canonical field representative. -/
theorem packed_val {packed : Nat} (upper : packed ≤ cfg.hi) : (packed : BLSScalar).val = packed :=
  ZMod.val_natCast_of_lt ((upper.trans_lt cfg.bounds).trans (by decide : 2 ^ 32 < blsOrder))

def native (pg : PedGens BlsG1) (s : DateRangePortStatement) : Agm.Range.Stmt BlsG1 Unit :=
  ⟨pg.Y0, pg.Y1, s.commitment, cfg.lo, cfg.hi, ()⟩

private def challengeFields (s : DateRangePortStatement) (t : DateRangePortFirst cfg.digitCount) :
    List (String × PluginField) :=
  let countBound := cfg.digitCount_le.trans (by decide : 32 ≤ 64)
  commonFields dateRangeId cfg.context s.digest s.nonce ++
    [("lo", uintField 4 cfg.lo (by decide)), ("hi", uintField 4 cfg.hi (by decide)),
      ("D", pointField s.commitment), ("Di", pointsField countBound t.digits),
      ("A", pointsField countBound t.first), ("B", pointsField countBound t.second)]

/-- The actual RP-7 hash input for the date instance. -/
def payload (s : DateRangePortStatement) (t : DateRangePortFirst cfg.digitCount) : ByteArray :=
  encode "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge" (cfg.challengeFields s t)

theorem payload_inj {s s' : DateRangePortStatement} {a a' : DateRangePortFirst cfg.digitCount}
    (h : cfg.payload s a = cfg.payload s' a') : s = s' ∧ a = a' := by
  have labels : (cfg.challengeFields s a).map Prod.fst = (cfg.challengeFields s' a').map Prod.fst := by
    simp only [challengeFields, commonFields, List.cons_append, List.nil_append, List.map_cons]
  have fields := encode_inj "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge" labels h
  simp only [challengeFields, commonFields, List.cons_append, List.nil_append,
    List.cons.injEq, Prod.mk.injEq, true_and, and_true] at fields
  obtain ⟨digest, nonce, commitment, digits, first, second⟩ := fields
  cases s
  cases s'
  cases a
  cases a'
  cases digestField_inj digest
  cases nonceField_inj nonce
  cases pointField_inj commitment
  cases pointsField_inj _ digits
  cases pointsField_inj _ first
  cases pointsField_inj _ second
  exact ⟨rfl, rfl⟩

private def firstMsg (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (p : Agm.Range.Proof BLSScalar BlsG1) : DateRangePortFirst cfg.digitCount :=
  let first := Agm.Range.firstMsg (cfg.native pg s) p
  ⟨fun i => first.Di.getD i.val 0, fun i => first.A.getD i.val 0, fun i => first.B.getD i.val 0⟩

private def unpackFirst {n : Nat} (f : DateRangePortFirst n) : Agm.Range.Commit BlsG1 :=
  ⟨List.ofFn f.digits, List.ofFn f.first, List.ofFn f.second⟩

private theorem unpackFirst_firstMsg (pg : PedGens BlsG1) {s : DateRangePortStatement}
    {p : Agm.Range.Proof BLSScalar BlsG1} (h : Agm.Range.checks (cfg.native pg s) p = true) :
    unpackFirst (cfg.firstMsg pg s p) = Agm.Range.firstMsg (cfg.native pg s) p := by
  have hSize : p.digits.length = cfg.digitCount := (Agm.Range.checks_spec h).2.2.1
  have pack {xs : List BlsG1} (hxs : xs.length = cfg.digitCount) :
      (List.ofFn fun i : Fin cfg.digitCount => xs.getD i.val 0) = xs := by
    apply List.ext_getElem (by simp [hxs])
    intro i hi hj
    rw [List.getElem_ofFn, Agm.getD_lt _ _ _ hj]
  generalize he : Agm.Range.firstMsg (cfg.native pg s) p = first
  have hD : first.Di.length = cfg.digitCount := by rw [← he]; simpa [Agm.Range.firstMsg] using hSize
  have hA : first.A.length = cfg.digitCount := by rw [← he]; simpa [Agm.Range.firstMsg] using hSize
  have hB : first.B.length = cfg.digitCount := by rw [← he]; simpa [Agm.Range.firstMsg] using hSize
  unfold firstMsg
  rw [he]
  cases first with
  | mk ds a b =>
    change Agm.Range.Commit.mk (List.ofFn _) (List.ofFn _) (List.ofFn _) = ⟨ds, a, b⟩
    rw [pack hD, pack hA, pack hB]

/-- The existing range equations, with a natural-number representative of the challenge. -/
def fs (pg : PedGens BlsG1) : CompactFS DateRangePortStatement (Agm.Range.Proof BLSScalar BlsG1)
    (DateRangePortFirst cfg.digitCount) Nat where
  checks s := (Agm.Range.fs (F := BLSScalar)).checks (cfg.native pg s)
  firstMsg := cfg.firstMsg pg
  chal _ p := p.c.val

theorem accepts (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (p : Agm.Range.Proof BLSScalar BlsG1) (answer : BLSScalar) :
    (cfg.fs pg).accepts s p answer.val = (Agm.Range.fs (F := BLSScalar)).accepts (cfg.native pg s) p answer := by
  change (_ && decide (p.c.val = answer.val)) = (_ && decide (p.c = answer))
  by_cases equality : p.c = answer
  · simp [equality]
    rfl
  · have hVal : p.c.val ≠ answer.val := fun h => equality (ZMod.val_injective _ h)
    simp [equality, hVal]

def verifierPort {Out : Type} (pg : PedGens BlsG1) (statement : Out → DateRangePortStatement)
    (proof : Out → Agm.Range.Proof BLSScalar BlsG1) : ScalarVerifierPort Out where
  Stmt := DateRangePortStatement
  Proof := Agm.Range.Proof BLSScalar BlsG1
  Commit := DateRangePortFirst cfg.digitCount
  fs := cfg.fs pg
  statement := statement
  proof := proof
  payload := cfg.payload
  payload_inj _ _ _ _ := cfg.payload_inj

/-- The range contract on the actual one-commitment date view. -/
def meaning (pg : PedGens BlsG1) : Meaning BLSScalar BlsG1 DateRangePortStatement where
  commits s := (DateRangePair.meaning (F := BLSScalar) pg).commits (cfg.native pg s)
  iss s := (DateRangePair.meaning (F := BLSScalar) pg).iss (cfg.native pg s)
  Wit := Nat × BLSScalar
  rel s := (DateRangePair.meaning (F := BLSScalar) pg).rel (cfg.native pg s)
  Brk := BLSScalar × BLSScalar
  breaks s := (DateRangePair.meaning (F := BLSScalar) pg).breaks (cfg.native pg s)

/-- The recovered scalar has the extracted packed integer as its canonical value,
    with no reduction across the field modulus. -/
theorem packed_relation (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (ops : List (BLSScalar × BLSScalar)) (w : Nat × BLSScalar) (h : (cfg.meaning pg).rel s ops w) :
    ops.map (fun opening => opening.1.val) = [w.1] ∧ cfg.lo ≤ w.1 ∧ w.1 ≤ cfg.hi := by
  change ops = [((↑w.1 : BLSScalar), w.2)] ∧ cfg.lo ≤ w.1 ∧ w.1 ≤ cfg.hi at h
  obtain ⟨rfl, lo, hi⟩ := h
  exact ⟨by simp [cfg.packed_val hi], lo, hi⟩

def extract (pg : PedGens BlsG1) (s : DateRangePortStatement) (p q : Agm.Range.Proof BLSScalar BlsG1) :
    (cfg.meaning pg).Result := DateRangePair.extract pg (cfg.native pg s) p q

theorem sound (pg : PedGens BlsG1) {s : DateRangePortStatement}
    {p q : Agm.Range.Proof BLSScalar BlsG1} (h : (cfg.fs pg).TranscriptPair s p q) :
    (cfg.meaning pg).Holds pg s (cfg.extract pg s p q) := by
  have same := congrArg unpackFirst h.2.2.1
  change unpackFirst (cfg.firstMsg pg s p) = unpackFirst (cfg.firstMsg pg s q) at same
  rw [cfg.unpackFirst_firstMsg pg h.1, cfg.unpackFirst_firstMsg pg h.2.1] at same
  have different : p.c ≠ q.c := fun sameC => h.2.2.2 (congrArg ZMod.val sameC)
  have hs := DateRangePair.sound (s := cfg.native pg s) pg rfl rfl ⟨h.1, h.2.1, same, different⟩
  unfold extract
  generalize DateRangePair.extract pg (cfg.native pg s) p q = result at hs ⊢
  cases result <;> exact hs

def pluginPort {Out : Type} (pg : PedGens BlsG1) (statement : Out → DateRangePortStatement)
    (proof : Out → Agm.Range.Proof BLSScalar BlsG1) : ScalarPluginPort (cfg.verifierPort pg statement proof) pg where
  meaning := cfg.meaning pg
  extract := cfg.extract pg
  sound := fun _ _ _ => cfg.sound pg
  wire := fun _ => cfg.wire

/-- EV-3's date view is a singleton at the registered BBS position. -/
theorem wired (pg : PedGens BlsG1) (s : DateRangePortStatement) (core : Fin coreCount → BlsG1)
    (h : s.commitment = core cfg.position) :
    (∀ i ∈ cfg.wire, i < (List.ofFn core).length) ∧
      (cfg.meaning pg).commits s = cfg.wire.map (fun i => (List.ofFn core).getD i 0) := by
  change _ ∧ [s.commitment] = _
  rw [h]
  exact wireOfPositions (fun _ : Fin 1 => cfg.position) core

end DateRangePortConfig

end DeviceBinding.AcceptedTranscript

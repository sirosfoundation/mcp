-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2ScalarSlots
import Socket.Proofs.Priv.BbsDateAdmissibleInterval

/-! # The honest DATE prover for the registered range verifier -/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding.AcceptedTranscript.G2

open CanonicalFourSlot Socket Star

set_option exponentiation.threshold 1024

section Date

variable {coreCount : Nat} (cfg : DateRangePortConfig coreCount)

def dateWidth : Nat := cfg.hi - cfg.lo

theorem dateWidth_pos : 0 < dateWidth cfg := Nat.sub_pos_of_lt cfg.interval

theorem dateDigitCount : cfg.digitCount = BbsDate.Profile.intervalLast (dateWidth cfg) + 1 := by
  simp [DateRangePortConfig.digitCount, Agm.Range.bases, BbsDate.Profile.intervalLast, dateWidth]

private theorem dateWeights :
    Agm.Range.bases (dateWidth cfg) = List.ofFn (BbsDate.Profile.intervalWeights (dateWidth cfg)) := by
  rw [BbsDate.Profile.intervalWeights_toList]
  rfl

variable (pg : PedGens BlsG1) (s : DateRangePortStatement)

def dateModel (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1)) :
    DateRange.Statement BLSScalar BlsG1 (BbsDate.Profile.intervalLast (dateWidth cfg)) where
  Y₀ := pg.Y0
  Y₁ := pg.Y1
  Cprime := s.commitment - (cfg.lo : BLSScalar) • pg.Y0
  bases := BbsDate.Profile.intervalBases BLSScalar (dateWidth cfg)
  last_nonzero := BbsDate.Profile.intervalBases_last_nonzero (dateWidth_pos cfg) <|
    ((Nat.sub_le _ _).trans_lt cfg.bounds).trans (by decide : 2 ^ 32 < blsOrder)
  cyclic := cyclic

def dateWitness (opening : BLSScalar × BLSScalar) :
    DateRange.Witness BLSScalar (BbsDate.Profile.intervalLast (dateWidth cfg)) :=
  ⟨BbsDate.Profile.intervalDigits (dateWidth cfg) (opening.1.val - cfg.lo), opening.2⟩

theorem dateWitness_related (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))
    (opening : BLSScalar × BLSScalar) (opens : Opens pg s.commitment opening)
    (lo : cfg.lo ≤ opening.1.val) (hi : opening.1.val ≤ cfg.hi) :
    DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg opening) := by
  have within : opening.1.val - cfg.lo ≤ dateWidth cfg := Nat.sub_le_sub_right hi _
  have reconstruction := BbsDate.Profile.intervalBases_weighted (F := BLSScalar)
    (dateWidth cfg) (opening.1.val - cfg.lo) (dateWidth_pos cfg) within
  change DateRange.weighted (BbsDate.Profile.intervalBases BLSScalar (dateWidth cfg)) (dateWitness cfg opening).bit •
      pg.Y0 + opening.2 • pg.Y1 = s.commitment - (cfg.lo : BLSScalar) • pg.Y0
  change DateRange.weighted (BbsDate.Profile.intervalBases BLSScalar (dateWidth cfg))
    (dateWitness cfg opening).bit = ((opening.1.val - cfg.lo : Nat) : BLSScalar) at reconstruction
  rw [reconstruction]
  change s.commitment = opening.1 • pg.Y0 + opening.2 • pg.Y1 at opens
  rw [opens]
  have sum : ((opening.1.val - cfg.lo : Nat) : BLSScalar) + (cfg.lo : BLSScalar) = opening.1 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel lo, ZMod.natCast_zmod_val]
  conv_rhs => rw [← sum, add_smul]
  abel

variable (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))
variable (opening : BLSScalar × BLSScalar) (tape : DateRange.Tape BLSScalar (BbsDate.Profile.intervalLast (dateWidth cfg)))

private def portDateFirst (t : DateRange.First BlsG1 (BbsDate.Profile.intervalLast (dateWidth cfg))) :
    DateRangePortFirst cfg.digitCount :=
  ⟨t.D ∘ Fin.cast (dateDigitCount cfg), t.A ∘ Fin.cast (dateDigitCount cfg),
    t.B ∘ Fin.cast (dateDigitCount cfg)⟩

/-- The actual range proof carries the challenge and one point with three responses per digit. -/
def dateProof (c : BLSScalar) : Agm.Range.Proof BLSScalar BlsG1 :=
  let model := dateModel cfg pg s cyclic
  let w := dateWitness cfg opening
  ⟨c, List.ofFn fun i => (DateRange.digitCommitments model w tape.1 i, DateRange.respond model w tape c i)⟩

private theorem getD_ofFn {n : Nat} {A : Type} (f : Fin n → A) (i : Fin n) (zero : A) :
    (List.ofFn f).getD i.val zero = f i := by
  simp

theorem dateProof_first (c : BLSScalar) :
    (cfg.fs pg).firstMsg s (dateProof cfg pg s cyclic opening tape c) =
      portDateFirst cfg (DateRange.first (dateModel cfg pg s cyclic) (dateWitness cfg opening) tape) := by
  let model := dateModel cfg pg s cyclic
  let w := dateWitness cfg opening
  let recovered := DateRange.recoverFirst model c (DateRange.digitCommitments model w tape.1)
    (DateRange.respond model w tape c)
  have recoveredFirst : recovered = DateRange.first model w tape := DateRange.recoverFirst_respond model w tape c
  rw [← recoveredFirst]
  change DateRangePortFirst.mk (fun i => (Agm.Range.firstMsg (cfg.native pg s)
    (dateProof cfg pg s cyclic opening tape c)).Di.getD i.val 0) _ _ = _
  unfold portDateFirst dateProof
  simp only [Agm.Range.firstMsg, List.map_ofFn]
  congr 1 <;> funext i <;>
    exact getD_ofFn _ (Fin.cast (dateDigitCount cfg) i) 0

private theorem zip_ofFn {n : Nat} {A B : Type} (a : Fin n → A) (b : Fin n → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn fun i => (a i, b i) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

theorem dateProof_accepts (hw : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg opening))
    (a : FieldWord) :
    (cfg.fs pg).accepts s (dateProof cfg pg s cyclic opening tape (scalarAnswer a)) (bbsScalarView a) = true := by
  rw [← scalarAnswer_val a, cfg.accepts]
  simp only [CompactFS.accepts, Agm.Range.fs, dateProof, decide_true, Bool.and_true]
  apply decide_eq_true
  refine ⟨cfg.interval, cfg.bounds, ?_, ?_⟩
  · rw [List.length_ofFn]
    change BbsDate.Profile.intervalLast (dateWidth cfg) + 1 = cfg.digitCount
    exact (dateDigitCount cfg).symm
  · change (List.zip (Agm.Range.bases (dateWidth cfg)) _ |>.map _).sum = _
    rw [dateWeights cfg, zip_ofFn, List.map_ofFn, List.sum_ofFn]
    exact DateRange.weighted_digitCommitments _ _ hw tape.1

variable {Device : Type} [SampleableType Device]

/-- DATE consumes exactly one challenge lookup for an admitted packed date. -/
noncomputable def dateFromTape : ScalarRun Device (Agm.Range.Proof BLSScalar BlsG1) := do
  let first := portDateFirst cfg (DateRange.first (dateModel cfg pg s cyclic) (dateWitness cfg opening) tape)
  let answer ← roStep (scalarKey 1 (cfg.payload s first))
  return dateProof cfg pg s cyclic opening tape (scalarAnswer answer.1)

/-- The saved reply is at the verifier's registered key and all earlier replies are preserved. -/
theorem dateFromTape_support (hw : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg opening))
    (cache : Cache Key (FieldWord × Device))
    {z : Agm.Range.Proof BLSScalar BlsG1 × Cache Key (FieldWord × Device)}
    (supported : z ∈ support ((dateFromTape cfg pg s cyclic opening tape).run cache)) :
    (∃ answer, z.2 (scalarKey 1 (cfg.payload s ((cfg.fs pg).firstMsg s z.1))) = some answer ∧
      (cfg.fs pg).accepts s z.1 (bbsScalarView answer.1) = true) ∧
    ∀ j reply, cache j = some reply → z.2 j = some reply := by
  simp only [dateFromTape, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at supported
  obtain ⟨a, ha, rfl⟩ := supported
  have lookup := scalarStep_support _ _ ha
  exact ⟨⟨a.1, by rw [dateProof_first]; exact lookup.1, dateProof_accepts cfg pg s cyclic opening tape hw a.1.1⟩,
    lookup.2⟩

end Date

end DeviceBinding.AcceptedTranscript.G2

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DateRecord
import Socket.Credential.PairReplayContract

/-! # Restricting signed DATE failure to a public test

This is a conjunction on the original experiment. Neither the verifier
nor the phase-two program changes. The test receives just the issuer's
public key, the nonce and the submitted output. The original game may
admit packets failing this test. No conditional probability is used. -/

namespace DeviceBinding.DateComparison.Slot
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L : ℕ} {Msg H Out Nonce : Type} {I : Scheme BLSScalar L}
  {Stmt Proof Commit : Fin 2 → Type}
  {S : StarSetting 2 Stmt Proof Commit H FieldWord Out}
  {X : Pair I BlsG1 Msg S} {R : X.frame.PublicRelation} (slot : Slot X R)
  [DecidableEq H] [SampleableType Nonce] [Fintype Nonce]
  [Inhabited Msg] [DecidableEq Msg]
  {R₁ R₂ T : Type} (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H FieldWord R₂ R₁ Msg Nonce Out I.Public L)
  (q₁ q₂ s : ℕ) (binds : ∀ i, Stmt i → Nonce → Prop)
  (test : I.Public → Nonce → Out → Prop)

noncomputable def absent : ℝ≥0∞ :=
  Pr{let z ← X.onlineOriginal J A}[X.Accepted binds z ∧
    test (I.pk z.1) z.2.2.1 z.2.2.2.1 ∧ ¬ slot.Backed z]

noncomputable def missed : ℝ≥0∞ :=
  Pr{let z ← X.onlineRetained J A q₂}[X.Accepted binds z.1.1 ∧
    test (I.pk z.1.1.1) z.1.1.2.2.1 z.1.1.2.2.2.1 ∧ ¬ slot.IssuedDate z.1]

noncomputable def missedWithRecord : ℝ≥0∞ :=
  Pr{let z ← X.onlineRetained J A q₂}[(X.Accepted binds z.1.1 ∧
    test (I.pk z.1.1.1) z.1.1.2.2.1 z.1.1.2.2.2.1 ∧ ¬ slot.IssuedDate z.1) ∧
      slot.Backed z.1.1]

omit [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg] in
theorem split_miss
    (law : (fun z => z.1.1) <$> X.onlineRetained J A q₂ =ᵈ X.onlineOriginal J A) :
    slot.missed J A q₂ binds test =
      slot.absent J A binds test + slot.missedWithRecord J A q₂ binds test := by
  rw [add_comm (slot.absent J A binds test),missed,absent,← law.prEvent_eq,prEvent_map]
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not (X.onlineRetained J A q₂) _
    (fun z => slot.Backed z.1.1)]
  refine congrArg (slot.missedWithRecord J A q₂ binds test + ·) (prEvent_congr _ _ _ ?_)
  intro z
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,fun ok => h.2.2 (slot.of_issued ok)⟩,h.2.2⟩⟩

omit [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg] in
theorem stricter (next : I.Public → Nonce → Out → Prop)
    (stronger : ∀ pk n o, next pk n o → test pk n o) :
    slot.absent J A binds next ≤ slot.absent J A binds test ∧
    slot.missed J A q₂ binds next ≤ slot.missed J A q₂ binds test := by
  constructor <;> exact prEvent_mono _ _ _ (fun _ h => ⟨h.1,stronger _ _ _ h.2.1,h.2.2⟩)

def Tested : Prop :=
  let error := (2 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
    ((q₂ + 2) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + X.onlineScans J A q₂
  ((fun z => z.1.1) <$> X.onlineRetained J A q₂ =ᵈ X.onlineOriginal J A) ∧
  ((fun z => (Pair.here z.1,z.2)) <$> X.onlineRetained J A q₂ = X.onlineRecovery J A q₂) ∧
  slot.missed J A q₂ binds test =
    slot.absent J A binds test + slot.missedWithRecord J A q₂ binds test ∧
  slot.absent J A binds test ≤ error ∧
  slot.missed J A q₂ binds test ≤ error ∧
  expRuns (X.onlineRetained J A q₂) ≤ (q₂ : ℝ≥0∞) + 3 ∧
  ∀ pk, IsQueryBoundP (X.forger A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP (X.reporter A q₂ pk) (fun q => q.isRight = true) s

theorem strengthen (prior : slot.Contract J A q₁ q₂ s binds) :
    slot.Tested J A q₁ q₂ s binds test := by
  refine ⟨prior.1.1,Pair.ReplayRecord.extractor X J A q₂,
    slot.split_miss J A q₂ binds test prior.1.1,prior.2.1 test,?_,prior.1.2.2,prior.2.2⟩
  exact (prEvent_mono _ _ _ (fun _ h => ⟨h.1,h.2.2⟩)).trans prior.1.2.1

end DeviceBinding.DateComparison.Slot

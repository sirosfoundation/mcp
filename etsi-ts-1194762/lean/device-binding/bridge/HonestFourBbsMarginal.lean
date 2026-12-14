-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import HonestFourPostPreparation
import DeviceBinding.AnonymousRegisteredHonestFreshBound

namespace DeviceBinding.AcceptedTranscript.G2
open CanonicalFourSlot OracleComp OracleSpec Socket ENNReal G1
set_option exponentiation.threshold 1024
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k Tom cfg)

namespace BbsMarginal
variable {D A : Type} [SampleableType D]

private theorem step (t : ProbComp (Key → FieldWord × D)) (j : Key)
    (law : (fun a => (a j).1) <$> t =ᵈ ($ᵗ FieldWord)) (f : FieldWord → A) :
    (t >>= fun a => Prod.fst <$> ((do
      let x ← roStep j
      pure (f x.1) : ScalarRun D A).run (fun addr => some (a addr)))) =ᵈ
      (Prod.fst <$> ((do
        let x ← roStep j
        pure (f x.1) : ScalarRun D A).run (fun _ => none))) := by
  simp only [StateT.run_bind,StateT.run_pure,(fun (a : Key → FieldWord × D) => Derived.roStep_run_cached j (fun addr => some (a addr)) rfl),roStep_run_fresh j (fun _ => (none : Option (FieldWord × D))) rfl,
    pure_bind,bind_map_left,map_pure]
  have u : (fun a : FieldWord × D => a.1) <$> ($ᵗ (FieldWord × D)) =ᵈ ($ᵗ FieldWord) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind,map_pure]
    exact (EvalDistEq.bind_right _ (fun x => EvalDistEq.bind_const _ (pure x))).trans (by rw [bind_pure])
  have eq := EvalDistEq.map (law.trans u.symm) f
  simp only [Function.comp_def,map_eq_bind_pure_comp,bind_assoc,pure_bind] at eq
  simpa only [map_bind,map_pure,Function.comp_def] using eq

variable (t : ProbComp (Key → FieldWord × h.DeviceReply))
def UniformAtFirst : Prop := ∀ coins : BbsCoins U N,
    (fun a => (a (bbsAttemptKey h.request h.bbsStatement h.bbsWitness h.bbsBuilder coins)).1) <$> t
      =ᵈ ($ᵗ FieldWord)

/-- Given the private coins, the first BBS attempt needs only the word
at that one address. No independence between different XMD outputs. -/
theorem first_tape (law : UniformAtFirst h t) (tape : BbsVectorPrivacy.AttemptTape BLSScalar U N) :
    (t >>= fun a => Prod.fst <$> ((h.bbsAttemptWithTape tape).run (fun addr => some (a addr)))) =ᵈ
      (Prod.fst <$> ((h.bbsAttemptWithTape tape).run (fun _ => none))) := by
  unfold FourEntryHolderConfig.bbsAttemptWithTape
  split
  · next valid =>
    let coins : BbsCoins U N := ((⟨tape.1.1, valid.1⟩, ⟨tape.1.2, valid.2⟩), tape.2)
    exact step t _ (law coins) _
  · simp only [StateT.run_pure,map_pure]
    exact EvalDistEq.bind_const t (pure (none : Option (BbsStageOutput L N)))


theorem first_wide (law : UniformAtFirst h t) :
    (t >>= fun a => Prod.fst <$> (h.bbsWideAttempt.run (fun addr => some (a addr)))) =ᵈ
      (Prod.fst <$> h.bbsWideAttempt.run (fun _ => none)) := by
  let coins := OracleComp.replicate (attemptScalarBudget U N)
    (Socket.wordResidue (r := blsOrder) <$> ($ᵗ FieldWord))
  let attempt := fun words => h.bbsAttemptWithTape (decodeAttemptTape (ZMod.finEquiv blsOrder).toEquiv words)
  change (t >>= fun a => Prod.fst <$> (coins >>= fun w => (attempt w).run (fun addr => some (a addr)))) =ᵈ
    (Prod.fst <$> (coins >>= fun w => (attempt w).run (fun _ => none)))
  simp only [map_bind]
  refine (EvalDistEq.bind_bind_swap t coins _).trans ?_
  exact EvalDistEq.bind_right coins fun w => first_tape h t law _

variable [AddCommGroup Tom] [Module TomScalar Tom]

/-- Average over the sampled table before testing success. This uses
only the single-address marginal for each possible first-attempt tape. -/
theorem stage_le (law : UniformAtFirst h t) (x : BLSScalar) (admitted : h.Admitted x) :
    Pr{let z ← (t >>= fun a => h.bbsWideStage.run (fun addr => some (a addr)))}[z.1 = none] ≤
      bbsFirstAttemptLoss U N + bbsAttemptSamplerLoss U N := by
  have move := (first_wide h t law).prEvent_eq (· = none)
  rw [← map_bind,prEvent_map,prEvent_map] at move
  refine le_trans ?_ (move.trans_le (h.bbsWideAttempt_empty_abort_le x admitted.related admitted.nonzeroCommitments))
  classical
  have stage : h.bbsWideStage = FourEntryHolderConfig.firstOrRetry h.bbsWideAttempt h.bbsRetries :=
    ite_eq_left admitted.nonzeroCommitments
  rw [stage]
  apply prEvent_bind_mono_of_forall_le
  intro a
  exact FourEntryHolderConfig.firstOrRetry_abort_le _ _ _


/-- The first-address law is the only table-distribution premise in this
post-preparation abort bound. The holder is fixed before sampling t. -/
theorem wide_abort_le (law : UniformAtFirst h t) (x : BLSScalar) (admitted : h.Admitted x)
    (signerTail : ℝ≥0∞)
    (hDigest : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
      let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← (t >>= fun a => (registeredReal h).run (fun addr => some (a addr)))}[z.1 = none] ≤
      bbsFirstAttemptLoss U N + bbsAttemptSamplerLoss U N + remainingLoss h signerTail := by
  refine le_trans ?_ (add_le_add (stage_le h t law x admitted) le_rfl)
  apply AnonymousEnrollment.MultiUser.DigestSigning.prEvent_bind_le_add
  intro a
  exact registeredReal_abort_any h _ x admitted signerTail hDigest

end BbsMarginal
end DeviceBinding.AcceptedTranscript.G2

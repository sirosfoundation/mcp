-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.DateRangeModel
import Socket.Proofs.Priv.Perfect

/-!
# RP-5 as a fixed-challenge distribution

The first `n` digit commitments and all response triples give free coordinates for the public
transcript set in `rp-5-privacy`. Reindex the uniform tape by these coordinates. The public sum
recovers the remaining digit commitment and the verifier equations recover the first message.
-/

open OracleComp OracleSpec

namespace Socket.DateRange

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : ℕ}

abbrev Transcript (F G : Type) (n : ℕ) := (Fin n → G) × Masks F n
abbrev Proof (F G : Type) (n : ℕ) := F × Digits n G × Masks F n

private noncomputable def initialCommitmentsEquiv (s : Statement F G n) (w : Witness F n) :
    (Fin n → F) ≃ (Fin n → G) :=
  Equiv.piCongrRight fun i =>
    (Equiv.ofBijective (fun o : F => o • s.Y₁) s.cyclic).trans
      (Equiv.addLeft (w.bit i.castSucc • s.Y₀))

private def responseEquiv (s : Statement F G n) (w : Witness F n) (o : Fin n → F) (c : F) :
    Masks F n ≃ Masks F n :=
  Equiv.piCongrRight fun i => Equiv.addRight (responseOffset s w o c i)

/-- The bijection from the scalar tape to the free transcript coordinates. Its inverse recovers
all initial openings and subtracts the response offsets at those openings. -/
noncomputable def transcriptEquiv (s : Statement F G n) (w : Witness F n) (c : F) :
    Tape F n ≃ Transcript F G n where
  toFun t := (initialCommitmentsEquiv s w t.1, responseEquiv s w t.1 c t.2)
  invFun v :=
    let o := (initialCommitmentsEquiv s w).symm v.1
    (o, (responseEquiv s w o c).symm v.2)
  left_inv t := by simp
  right_inv v := by simp

private theorem initialCommitments_eq (s : Statement F G n) (w : Witness F n) (o : Fin n → F) :
    initialCommitmentsEquiv s w o = Fin.init (digitCommitments s w o) := by
  funext i
  simp [initialCommitmentsEquiv, Fin.init, digitCommitments, digitOpenings, fillLast]

/-- The free coordinates describe exactly RP-5's public set, including the final digit. -/
def transcriptSetEquiv (s : Statement F G n) :
    Transcript F G n ≃ {t : Digits n G × Masks F n // weighted s.bases t.1 = s.Cprime} where
  toFun v := ⟨(fillLast s.bases s.Cprime v.1, v.2), weighted_fillLast s.bases s.last_nonzero _ _⟩
  invFun v := (Fin.init v.val.1, v.val.2)
  left_inv v := by simp [fillLast]
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · change fillLast s.bases s.Cprime (Fin.init v.val.1) = v.val.1
      exact (congrArg (fun target => fillLast s.bases target (Fin.init v.val.1)) v.property.symm).trans
        (fillLast_weighted s.bases s.last_nonzero _)
    · rfl

/-- The public observation expands the final digit commitment and reconstructs the first message
using only the public statement, challenge and transcript coordinates. -/
def observe (s : Statement F G n) (c : F) (v : Transcript F G n) : First G n × Option (Masks F n) :=
  (recoverFirst s c (fillLast s.bases s.Cprime v.1) v.2, some v.2)

/-- The public observation agrees pointwise with the full honest fixed-challenge attempt. -/
theorem observe_transcriptEquiv (s : Statement F G n) (w : Witness F n)
    (hw : Related s w) (c : F) (t : Tape F n) :
    observe s c (transcriptEquiv s w c t) = (first s w t, some (respond s w t c)) := by
  have hD : fillLast s.bases s.Cprime (initialCommitmentsEquiv s w t.1) = digitCommitments s w t.1 := by
    rw [initialCommitments_eq, ← weighted_digitCommitments s w hw t.1]
    exact fillLast_weighted s.bases s.last_nonzero _
  change (recoverFirst s c (fillLast s.bases s.Cprime (initialCommitmentsEquiv s w t.1))
    (respond s w t c), some (respond s w t c)) = _
  rw [hD, recoverFirst_respond]

section Entry

variable [DecidableEq G]

/-- The entry's validity test is the group-level witness relation. -/
def relatedCheck (s : Statement F G n) (w : Witness F n) : Bool :=
  decide (weighted s.bases w.bit • s.Y₀ + w.opening • s.Y₁ = s.Cprime)

theorem relatedCheck_iff (s : Statement F G n) (w : Witness F n) :
    relatedCheck s w = true ↔ Related s w := by simp [relatedCheck, Related]

variable [SampleableType F]

/-- The group-level range entry on valid input and successful public framing. -/
noncomputable def entry : EntryProver (Statement F G n) (Witness F n) (First G n) (Tape F n) F
    (Masks F n) (Proof F G n) relatedCheck where
  ids :=
    { commit := fun s w => (fun t => (first s w t, t)) <$> ($ᵗ Tape F n)
      respond := fun s w t c => pure (some (respond s w t c))
      verify := fun s a c z => by
        classical
        exact decide (weighted s.bases a.D = s.Cprime ∧ recoverFirst s c a.D z = a) }
  tries := 1
  toProof := fun a c z => (c, a.D, z)

variable [SampleableType G]

/-- The date-range entry samples the same fixed-challenge law for every valid witness. -/
theorem wiPerChallenge_entry : WIPerChallenge (entry (F := F) (G := G) (n := n)) := by
  refine wiPerChallenge_of_uniformTranscript (Tape := fun _ => Tape F n)
    (Transcript := fun _ _ => Transcript F G n) entry observe transcriptEquiv ?_
  intro s w c hw
  have h : Related s w := (relatedCheck_iff s w).mp hw
  simp only [EntryProver.attemptAt, entry, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right ($ᵗ Tape F n : ProbComp (Tape F n)) fun t => ?_
  simp only [Function.comp_apply, observe_transcriptEquiv s w h]
  exact EvalDistEq.rfl

/-- The date-range stage preserves the honest-proof and cache law from any initial cache, for
any hash address derived from its public statement and first message. -/
theorem privPerfect_entry {H : Type} [DecidableEq H]
    (hashIn : Statement F G n → First G n → H) :
    PrivPerfect Related (entry.prove hashIn) := by
  intro s w w' hw hw' σ
  exact privPerfect entry hashIn wiPerChallenge_entry s w w'
    ((relatedCheck_iff s w).mpr hw) ((relatedCheck_iff s w').mpr hw') σ

end Entry

end Socket.DateRange

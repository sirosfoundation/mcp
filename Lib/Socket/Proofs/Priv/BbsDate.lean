-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateModel
import Socket.Proofs.Priv.Perfect

/-!
# NP-2 on the challenge-querying path

The image contains every unfiltered scalar response. The public filtering rule then decides
whether the prover returns a response. This includes the first message of every response abort,
even when the challenge is zero. The initial zero randomizer check precedes this experiment.
-/

open OracleComp OracleSpec

namespace Socket.BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ}

abbrev Transcript (F G : Type) [Zero G] (u : ℕ) := (Nonzero G × Nonzero G) × Scalars F u

/-- The order of scalar coordinates matches the sequence of BBS proof masks. -/
def scalarsEquiv : Scalars F u ≃ F × F × F × (Fin (u + 1) → F) × F where
  toFun z := (z.e, z.r₁, z.r₃, z.m, z.s)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _, _, _⟩; rfl

instance [SampleableType F] : SampleableType (Scalars F u) :=
  SampleableType.ofEquiv scalarsEquiv.symm

private noncomputable def scaleEquiv (s : Statement F G G₂ u) (a : Nonzero G) : Nonzero F ≃ Nonzero G :=
  (Equiv.ofBijective (fun z : F => z • a.val) (s.cyclic a)).subtypeEquiv fun z => by
    change z ≠ 0 ↔ z • a.val ≠ 0
    simp [smul_eq_zero, a.property]

private def multiplyEquiv (r : Nonzero F) : Nonzero F ≃ Nonzero F :=
  (Equiv.mulRight₀ r.val r.property).subtypeEquiv fun z => by
    change z ≠ 0 ↔ z * r.val ≠ 0
    simp [r.property]

/-- Recover the two nonzero randomizers from the randomized points. One first inverts `D`,
then uses that randomizer as a nonzero factor in the map to `Abar`. -/
noncomputable def randomizerEquiv (s : Statement F G G₂ u) (w : Witness F G u) (h : Related s w) :
    Randomizers F ≃ Nonzero G × Nonzero G :=
  let e₂ := scaleEquiv s ⟨signedPoint s w, h.signed_nonzero⟩
  let e₁ := fun r₂ => (multiplyEquiv r₂).trans (scaleEquiv s ⟨w.A, h.signature_nonzero⟩)
  { toFun := fun r => (e₁ r.2 r.1, e₂ r.2)
    invFun := fun a => ((e₁ (e₂.symm a.2)).symm a.1, e₂.symm a.2)
    left_inv := by intro r; simp
    right_inv := by intro t; simp }

private def responseEquiv (w : Witness F G u) (r : Randomizers F) (c : F) :
    Scalars F u ≃ Scalars F u :=
  (scalarsEquiv.trans (Equiv.addRight (scalarsEquiv (offsets w r c)))).trans scalarsEquiv.symm

/-- A bijection of the entire nonzero-randomizer tape and unfiltered transcript coordinates. -/
noncomputable def transcriptEquiv (s : Statement F G G₂ u) (w : Witness F G u) (h : Related s w)
    (c : F) : Tape F u ≃ Transcript F G u :=
  let er := randomizerEquiv s w h
  { toFun := fun t => (er t.1, responseEquiv w t.1 c t.2)
    invFun := fun v => (er.symm v.1, (responseEquiv w (er.symm v.1) c).symm v.2)
    left_inv := by intro t; simp
    right_inv := by intro v; simp }

open Classical in
/-- The Boolean validity used in the socket entry. -/
noncomputable def relatedCheck (s : Statement F G G₂ u) (w : Witness F G u) : Bool :=
  decide (Related s w)

theorem relatedCheck_iff (s : Statement F G G₂ u) (w : Witness F G u) :
    relatedCheck s w = true ↔ Related s w := by simp [relatedCheck]

open Classical in
/-- Response filtering, including serialization's rejection of every zero scalar field. -/
noncomputable def finalize (s : Statement F G G₂ u) (a : First G) (c : F) (z : Scalars F u) :
    Option (Scalars F u) :=
  if Accepts s a c z then some z else none

/-- Reconstruct the attempted first message and apply the public response filter. -/
noncomputable def observe (s : Statement F G G₂ u) (x c : F) (v : Transcript F G u) :
    First G × Option (Scalars F u) :=
  let a := recoverFirst s v.1.1.val (x • v.1.1.val) v.1.2.val c v.2
  (a, finalize s a c v.2)

theorem observe_transcriptEquiv (s : Statement F G G₂ u) (w : Witness F G u) (h : Related s w)
    (c : F) (t : Tape F u) :
    observe s w.x c (transcriptEquiv s w h c t) =
      (first s w t, finalize s (first s w t) c (responses w t c)) := by
  let a := recoverFirst s (points s w t.1).1 (w.x • (points s w t.1).1) (points s w t.1).2 c
    (responses w t c)
  change (a, finalize s a c (responses w t c)) = _
  dsimp only [a]
  rw [recoverFirst_responses s w h]

section Entry

variable [SampleableType F] [SampleableType (Nonzero F)]

/-- The group-level BBS entry from ProofInit's nonzero-randomizer branch, with four attempts. -/
noncomputable def entry : EntryProver (Statement F G G₂ u) (Witness F G u) (First G) (Tape F u) F
    (Scalars F u) (Proof F G u) relatedCheck where
  ids :=
    { commit := fun s w => (fun t => (first s w t, t)) <$> ($ᵗ Tape F u)
      respond := fun s w t c => pure (finalize s (first s w t) c (responses w t c))
      verify := fun s a c z => by
        classical
        exact decide (Accepts s a c z ∧ recoverFirst s a.Abar a.Bbar a.D c z = a ∧
          ∃ x : F, x • s.bp₂ = s.pk ∧ a.Bbar = x • a.Abar) }
  tries := 4
  toProof := fun a c z => (a.Abar, a.Bbar, a.D, z, c)

variable [SampleableType (Nonzero G)]

/-- The full fixed-challenge law on the challenge-querying path, including every response
abort's first message. The issuer exponent need only agree with the public key. -/
theorem attemptAt_eq_public (s : Statement F G G₂ u) (w : Witness F G u) (h : Related s w)
    (x c : F) (hx : x • s.bp₂ = s.pk) :
    entry.attemptAt s w c =ᵈ (observe s x c <$> ($ᵗ Transcript F G u)) := by
  have hw : w.x = x := smul_left_injective F s.bp₂_nonzero (h.key_eq.trans hx.symm)
  rw [← hw]
  refine EvalDistEq.trans ?_ (uniformTranscript_observe (transcriptEquiv s w h c) (observe s w.x c))
  simp only [EntryProver.attemptAt, entry, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right ($ᵗ Tape F u : ProbComp (Tape F u)) fun t => ?_
  simp only [Function.comp_apply, observe_transcriptEquiv s w h]
  exact EvalDistEq.rfl

/-- Local BBS witness indistinguishability for the branch that queries a challenge. -/
theorem wiPerChallenge_entry : WIPerChallenge (entry (F := F) (G := G) (G₂ := G₂) (u := u)) := by
  intro s w w' hw hw' c
  have h := (relatedCheck_iff s w).mp hw
  have h' := (relatedCheck_iff s w').mp hw'
  have hx := h.key_eq
  exact (attemptAt_eq_public s w h w.x c hx).trans (attemptAt_eq_public s w' h' w.x c hx).symm

end Entry

end Socket.BbsDate

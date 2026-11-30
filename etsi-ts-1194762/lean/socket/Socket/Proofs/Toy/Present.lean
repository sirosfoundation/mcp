-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Toy.Slots
import Socket.Proofs.S1

/-!
# P1.27 Non-vacuity: a toy honest presentation meeting the hypotheses of (S1)

One Schnorr proof of the holder's secret `x` (statement `x·g`), as an `EntryProver` (VCV-io's
identification scheme with aborts; it never aborts, one attempt):
- `schnorrEP_complete`: `ProverComplete` with `δ = 0`;
- `toyHonest`: the honest presentation (no openings, output the statement and the proof);
  `AssembleOK` and `Valid` hold;
- `toy_s1`: by (S1), for every oracle function the presentation is accepted with probability 1.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Toy

open Star

variable {F G : Type} [Field F] [DecidableEq F] [SampleableType F] [AddCommGroup G] [Module F G]
  [DecidableEq G]

/-- Schnorr as an identification scheme with aborts (it never aborts), with one attempt. -/
def schnorrEP (g : G) : EntryProver G F G F F F (F × F) (fun s w => decide (w • g = s)) where
  ids :=
    { commit := fun _ _ => do
        let r ← $ᵗ F
        pure (r • g, r)
      respond := fun _ w r c => pure (some (r + c * w))
      verify := fun s R c z => decide (z • g = R + c • s) }
  tries := 1
  toProof := fun _ c z => (c, z)

/-- The hash input of the toy proof: its statement and first message. -/
def toyHashIn (s : G) (a : G) : G × G := (s, a)

omit [DecidableEq F] in
theorem schnorrEP_run (g : G) (s : G) (w : F) (f : G × G → F) :
    simulateQ (fnImpl f) ((schnorrEP g).prove toyHashIn s w) =
      (fun r => some (f (s, r • g), r + f (s, r • g) * w)) <$> ($ᵗ F) := by
  simp only [EntryProver.prove, schnorrEP, EntryProver.fsRun]
  simp only [liftComp_bind, liftComp_pure, simulateQ_bind, simulateQ_pure, fnImpl_liftComp,
    bind_assoc, pure_bind, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  simp [fnImpl, toyHashIn]

/-- **Completeness of the toy proof** with `δ = 0`. -/
theorem schnorrEP_complete (g : G) :
    ProverComplete (schnorrFS g id (id : F → F)) toyHashIn (fun s w => w • g = s)
      ((schnorrEP g).prove toyHashIn) 0 := by
  intro s w hw f
  rw [schnorrEP_run]
  refine ⟨by simp, fun π hπ => ?_⟩
  simp only [support_map, Set.mem_image, Option.some.injEq] at hπ
  obtain ⟨r, -, rfl⟩ := hπ
  simp only [CompactFS.accepts, schnorrFS, id, Bool.true_and, toyHashIn]
  apply decide_eq_true
  show f (s, r • g) = f (s, (r + f (s, r • g) * w) • g - f (s, r • g) • s)
  rw [← hw, add_smul, mul_smul, add_sub_cancel_right]

/-- The toy setting: one Schnorr proof, output the statement and the proof. -/
def toyS1 (g : G) : StarSetting 1 (fun _ => G) (fun _ => F × F) (fun _ => G) (G × G) F
    (G × (F × F)) where
  fs _ := schnorrFS g id id
  stmt _ o := o.1
  proof _ o := o.2
  hashIn _ := toyHashIn
  hashIn_inj _ _ _ _ _ h := by simpa [toyHashIn] using h
  ok _ := true

/-- The toy honest presentation of the secret `x`. -/
def toyHonest (g : G) : Honest (toyS1 (F := F) g) where
  Req := Unit
  Cred := F
  Opn := Unit
  Pub := G
  sampleOpn _ := pure ()
  pub _ x _ := x • g
  stmt _ pb := pb
  Wit _ := F
  wit _ x _ := x
  rel := fun _ s (w : F) => w • g = s
  prover _ := (schnorrEP g).prove toyHashIn
  assemble pb πs := (pb, πs 0)

/-- **(S1) for the toy presentation**: accepted with probability 1 for every oracle function. -/
theorem toy_s1 (g : G) (x : F) (f : G × G → F) :
    1 ≤ Pr{let r ← simulateQ (fnImpl f) ((toyHonest g).present () x)}[
      ∃ o, r = some o ∧ (toyS1 g).accepts o (fun i => f ((toyS1 g).hashOf i o)) = true] := by
  have h := s1 (toyHonest (F := F) g) (fun _ => 0) (fun _ => schnorrEP_complete g)
    (fun _ _ _ _ _ => ⟨rfl, fun i => ⟨rfl, by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl⟩⟩)
    () x (fun _ _ _ => rfl) f
  simpa using h

end Socket.Toy

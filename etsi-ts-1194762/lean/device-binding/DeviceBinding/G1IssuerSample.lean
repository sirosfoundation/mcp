-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsVectorPrivacy

/-! # The Tessaro–Zhu auxiliary pair for the BBS vector simulator

Following Tessaro and Zhu, Revisiting BBS Signatures, §5.2, use one
auxiliary (U, x • U) with U nonzero. The sampling program takes the
two points. The consistency equation with x appears only in the proof.
The law includes the pre-hash abort and the post-challenge abort. -/

namespace DeviceBinding.BbsVectorPrivacy
open OracleComp OracleSpec

structure IssuerSample (G : Type) [Zero G] where
  U : Nonzero G
  V : G

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G]
  {hidden count : ℕ}

def IssuerSample.Valid (t : IssuerSample G) (x : F) : Prop := t.V = x • t.U.val

/-- A public pairing test suffices to establish sample consistency
under the installed key equation and nondegeneracy at the base. -/
theorem IssuerSample.valid_of_pairing {GT : Type} [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT] (pair : G →ₗ[F] G₂ →ₗ[F] GT)
    (base pk : G₂) (t : IssuerSample G) (x : F) (key : pk = x • base)
    (nd : ∀ D, pair D base = 0 → D = 0) (test : pair t.U.val pk = pair t.V base) :
    t.Valid x := by
  rw [key, map_smul] at test
  apply sub_eq_zero.mp
  apply nd
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, test, sub_self]

private noncomputable def checked (r : F × F) : Option (Nonzero F × Nonzero F) := by
  classical
  exact if h : r.1 ≠ 0 ∧ r.2 ≠ 0 then some (⟨r.1,h.1⟩, ⟨r.2,h.2⟩) else none

variable [SampleableType F] (s : Statement F G G₂ hidden count)

private noncomputable def responses (c : F) (A B D : G) :
    ProbComp (Option (Announcements G count) × Option (Masks F hidden count)) := by
  classical
  exact (fun a => (some a.1, a.2)) <$> ((fun z : Masks F hidden count =>
    let a := recoverFirst s A B D c z
    (a, if ValidResponse s a c z then some z else none)) <$> ($ᵗ (Masks F hidden count)))

private noncomputable def bySample (t : IssuerSample G) (c : F) (r : F × F) :
    ProbComp (Option (Announcements G count) × Option (Masks F hidden count)) :=
  match checked r with
  | none => pure (none, none)
  | some q => responses s c (q.1.val • t.U.val) (q.1.val • t.V) (q.2.val • t.U.val)

/-- The first scalar rerandomizes both sample points. The second scalar
is independent. A zero in either position aborts before the query. -/
noncomputable def rawSampleSim (t : IssuerSample G) (c : F) :
    ProbComp (Option (Announcements G count) × Option (Masks F hidden count)) :=
  ($ᵗ (F × F)) >>= bySample s t c

private noncomputable def byExponent (base : Nonzero G) (x c : F) (r : F × F) :
    ProbComp (Option (Announcements G count) × Option (Masks F hidden count)) :=
  match checked r with
  | none => pure (none, none)
  | some q => responses s c (q.1.val • base.val) (x • q.1.val • base.val) (q.2.val • base.val)

private theorem expose (base : Nonzero G) (x c : F) :
    rawLocalSim s base x c = (($ᵗ (F × F)) >>= byExponent s base x c) := by
  rfl

/-- For the very same base, even the programs agree. -/
theorem rawSampleSim_same_base (t : IssuerSample G) (x c : F) (valid : t.Valid x) :
    rawSampleSim s t c = rawLocalSim s t.U x c := by
  rw [rawSampleSim, expose]
  refine bind_congr fun r => ?_
  unfold bySample byExponent
  cases checked r with
  | none => rfl
  | some q =>
    dsimp only
    rw [show t.V = x • t.U.val from valid, smul_comm q.1.val x]

/-- Every valid pair gives the original distribution. The scalar relating
U to the original base is used to prove an equivalence of random tapes.
It is never an input to, or computed by, the sampling program. -/
theorem rawSampleSim_law (t : IssuerSample G) (base : Nonzero G) (x c : F)
    (valid : t.Valid x) (cyclic : Function.Surjective (fun a : F => a • base.val)) :
    rawSampleSim s t c =ᵈ rawLocalSim s base x c := by
  classical
  obtain ⟨u, hu⟩ := cyclic t.U.val
  change u • base.val = t.U.val at hu
  have nz : u ≠ 0 := by
    intro z
    exact t.U.property (by rw [← hu,z,zero_smul])
  let e := Equiv.mulRight₀ u nz
  let swap := Equiv.prodCongr e e
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective swap.bijective).bind_left
    (byExponent s base x c)
  rw [bind_map_left] at law
  rw [rawSampleSim_same_base s t x c valid, expose, expose]
  refine (EvalDistEq.rfl.bind fun r => ?_).trans law
  change byExponent s t.U x c r =ᵈ byExponent s base x c (r.1 * u, r.2 * u)
  unfold byExponent checked
  by_cases ok : r.1 ≠ 0 ∧ r.2 ≠ 0
  · have ok' : r.1 * u ≠ 0 ∧ r.2 * u ≠ 0 := ⟨mul_ne_zero ok.1 nz, mul_ne_zero ok.2 nz⟩
    simp only [dite_eq_left ok, dite_eq_left ok', mul_smul, hu]
    exact EvalDistEq.rfl
  · have bad : ¬ (r.1 * u ≠ 0 ∧ r.2 * u ≠ 0) := fun h =>
      ok ⟨fun z => h.1 (by rw [z,zero_mul]), fun z => h.2 (by rw [z,zero_mul])⟩
    simp only [dite_eq_right ok, dite_eq_right bad]
    exact EvalDistEq.rfl

end DeviceBinding.BbsVectorPrivacy

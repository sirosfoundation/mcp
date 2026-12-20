-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDrawRefusal

/-! # One fresh signing call before the honest request

Fix the admitted input and signing domain. On a refusal the record is
absent and the continuation is not run. Otherwise the result retains the
exact successful input and signature as well as the continuation's output.
No signing randomness is selected by conditioning on success. -/

namespace DeviceBinding.BbsDraw
open Star Socket Socket.Credential AnonymousEnrollment OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {L : ℕ} {G A : Type} [AddCommGroup G] [Module BLSScalar G]
    (g : SigGens G L) (dom x : BLSScalar) (M : Fin L → BLSScalar)
    (next : G → BLSScalar → ProbComp A)

abbrev Run (G : Type) (L : ℕ) (A : Type) :=
  Option ((Fin L → BLSScalar) × (G × BLSScalar) × A)

noncomputable def issue : ProbComp (Run G L A) := do
  let e ← exponents
  match checkedBbsSign g dom x e M with
  | none => pure none
  | some (a,y) =>
    let z ← next a y
    pure (some (M,(a,y),z))

def succeeds (good : A → Prop) : Run G L A → Prop
  | none => False
  | some (v,(a,e),z) => v = M ∧ checkedBbsSign g dom x e M = some (a,e) ∧
      SigEq g dom x v a e ∧ good z

variable (good : A → Prop) (key : x ≠ 0) (nz : Bm g dom M ≠ 0)
include key nz

theorem single (ε : ℝ≥0∞)
    (wallet : ∀ a e, e ≠ 0 → SigEq g dom x M a e →
      Pr{let z ← next a e}[¬ good z] ≤ ε) :
    Pr{let z ← issue g dom x M next}[¬ succeeds g dom x M good z] ≤
      2 / (blsOrder : ℝ≥0∞) + ε := by
  unfold issue
  rw [← excluded x key]
  refine prEvent_bind_le_prEvent_add_of_support _ _
    (fun e => e = 0 ∨ x + e = 0) _ ?_
  intro e he ok
  obtain ⟨ne,den⟩ := not_or.mp ok
  obtain ⟨signed,eq⟩ := checkedBbsSign_success g dom x e M key ne den nz
  simp only [signed]
  let a := (x + e)⁻¹ • Bm g dom M
  let f : A → Run G L A := fun z => some (M,(a,e),z)
  change Pr{let z ← next a e >>= pure ∘ f}[¬ succeeds g dom x M good z] ≤ ε
  rw [← map_eq_bind_pure_comp,prEvent_map]
  refine le_trans ?_ (wallet a e ne eq)
  exact prEvent_mono _ _ _ (fun z hz h => hz ⟨rfl,signed,eq,h⟩)

end DeviceBinding.BbsDraw

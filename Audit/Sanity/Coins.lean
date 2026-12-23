import Audit.Sanity.Support
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Model.Examples
theorem toss {T : Type} (k : Bool → Law T) (p : T → Prop) :
    probability (fair >>= k) p = (probability (k false) p + probability (k true) p)/2 := by
  unfold probability fair
  rw [bind_map_left, map_bind, prEvent_bind _ _ (measurable_of_finite _),
    ProbComp.lintegral_evalDist_uniformFin, Fin.sum_univ_two]
  norm_num

theorem fairEq (b : Bool) : probability fair (· = b) = (2 : Cost)⁻¹ := by
  change probability (fair >>= pure) (· = b) = _
  rw [toss]
  cases b <;> simp
-- The parameter of uniformFin is the predecessor of the cardinality.
example : probability Examples.fair (· = true) = (2 : Cost)⁻¹ := fairEq true
theorem supportFair (b : Bool) : possible fair b := by
  by_contra hn
  have he := (OracleComp.prEvent_eq_zero_iff fair (· = b)).mpr (by
    intro x h hx; exact hn (hx ▸ h))
  have he' : probability fair (· = b) = 0 := he
  rw [fairEq] at he'
  simp at he'
theorem byEvent {A : Type} (x y : Law A) (p : A → Prop)
    (hx : probability x p = 1) (hy : probability y p = 0) : distance x y = 1 := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have h : probability x p ≤ probability y p + distance x y :=
    prEvent_le_prEvent_add_measureETVDist x y p (by intro a _; trivial)
  rw [hx,hy,zero_add] at h
  exact le_antisymm (distOne x y) h
theorem zeroDist {A : Type} (x y : Law A) (h : sameLaw x y) : distance x y = 0 := by
  let : MeasurableSpace A := ⊤
  apply (measureETVDist_eq_zero_iff x y).mpr
  ext s hs
  have he := h (· ∈ s)
  rw [prEvent_eq_evalDist x _ (by intro a _; trivial),
      prEvent_eq_evalDist y _ (by intro a _; trivial)] at he
  exact he
end Sanity

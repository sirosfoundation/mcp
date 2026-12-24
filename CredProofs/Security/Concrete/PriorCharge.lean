import CredProofs.Security.Concrete.Uniform
import CredProofs.Security.Privacy.Once

/-! §VII. Pay once per covered cell. The projection uses a single original opening even when two predicates share it. The cover may depend on the entire current table. -/
namespace CredProofs.Security.Concrete.PriorCharge
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Lemmas.Probability.Bind Lemmas.Probability.Events
variable {A W T G : Type} [AddCommGroup G] [Module Fr G]
noncomputable section

def size (t : Table A W) : Nat := {a | (t a).isSome}.ncard

theorem bounded (t : Table A W) (n : Nat)
    (bound : Model.Replay.cover n (fun a => (t a).isSome)) : size t ≤ n := by
  classical
  obtain ⟨xs,hx,cover⟩ := bound
  have sub : {a | (t a).isSome} ⊆ (↑xs.toFinset : Set A) :=
    fun a ha => List.mem_toFinset.mpr (cover a ha)
  exact (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans (by
    rw [Set.ncard_coe_finset]
    exact (List.toFinset_card_le _).trans hx)

def touched (t : Table A W) (look : T → Fin 4 → A) (v : T) : Prop :=
  ∃ i, (t (look v i)).isSome

theorem price (p : Law T) (t : Table A W) (look : T → Fin 4 → A)
    (coin : T → Fr) (pick : A → G) (fixed h : G) (hh : h ≠ 0)
    (finite : Oracle.consistent t)
    (unif : coin <$> p =ᵈ draw Fr)
    (coord : ∀ v i, pick (look v i) = fixed + coin v • h) :
    probability p (touched t look) ≤ (size t : Cost)/scalarOrder := by
  let old := {a | (t a).isSome}
  have fin : old.Finite := finite
  let xs := fin.toFinset.toList
  have len : size t = xs.length := by
    rw [show size t = old.ncard from rfl,Set.ncard_eq_toFinset_card old fin]
    simp only [xs,Finset.length_toList]
  let atCell := fun a v => ∃ i, look v i = a
  rw [len,div_eq_mul_inv]
  have each (a : A) (ha : a ∈ xs) :
      probability p (atCell a) ≤ (scalarOrder : Cost)⁻¹ := by
    by_cases h₀ : ∃ v, atCell a v
    · obtain ⟨v,i,hv⟩ := h₀
      have atom := unif.prEvent_eq (· = coin v)
      rw [prEvent_map] at atom
      refine (prob_mono p (F:=fun u => coin u = coin v) ?_).trans_eq ?_
      · rintro u _ ⟨j,hu⟩
        apply smul_left_injective Fr hh
        exact add_left_cancel ((coord u j).symm.trans (by rw [hu,← hv,coord]))
      · rw [← order]
        exact atom.trans (atoms _ _)
    · apply le_trans (b:=0) _ zero_le
      exact le_of_eq (prEvent_eq_zero_of_forall_mem_support p _ (fun v _ hv => h₀ ⟨v,hv⟩))
  refine le_trans ?_ (over_list p xs atCell _ each)
  apply prob_mono
  rintro v _ ⟨i,hi⟩
  exact ⟨look v i,Finset.mem_toList.mpr (fin.mem_toFinset.mpr hi),i,rfl⟩
end

end CredProofs.Security.Concrete.PriorCharge

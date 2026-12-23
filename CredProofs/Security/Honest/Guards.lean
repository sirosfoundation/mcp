import CredProofs.Schemes.Attempts
import CredProofs.Lemmas.Probability.Rate

/-! App. C. Guard-to-success bounds retain the refusal outcomes. Positivity supplies a supported successful run. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Guards
open OracleComp ENNReal Schemes Primitives

open Lemmas.Probability.Rate Lemmas.Probability.Bind
variable {F : Type} [Fintype F]

theorem rate (d : Law F) (u : uniform d) (x : F) :
    probability d (fun a => a ≠ x) = 1 - (Fintype.card F : Cost)⁻¹ := by
  rw [← u x]
  exact prEvent_not_eq_one_sub _ _

theorem positive (big : 1 < Fintype.card F) (n : Nat) :
    (1 - (Fintype.card F : Cost)⁻¹)^n ≠ 0 := by
  apply pow_ne_zero
  have above : (1 : Cost) < Fintype.card F := by exact_mod_cast big
  exact (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr above)).ne'

theorem all (s : Showing) (m : Fin 6 → Nat) (nonce : Law s.N) {n : Nat}
    (d : Law F) (bad : Fin n → F) (play : (Fin n → F) → Law s.Observation)
    (big : 1 < Fintype.card F) (u : uniform d) (guards : s.guards m nonce d bad play) :
    probability (s.run m nonce) (Wallet.success m s.valid) =
      (1 - (Fintype.card F : Cost)⁻¹)^n ∧
    ∃ z, possible (s.run m nonce) z ∧ Wallet.success m s.valid z := by
  obtain ⟨eq,ok⟩ := guards
  have h := (eq.prEvent_eq (Wallet.success m s.valid)).symm.trans
    ((decide_at _ _ _ (fun t => ∀ i, t i ≠ bad i) (fun t _ => ok t)).trans
      (each d (fun i a => a ≠ bad i) _ (fun i => rate d u _)))
  exact ⟨h,live _ _ (h.trans_ne (positive big n))⟩

theorem numerical (pm : Bool) :
    (18 + 3*(pm.toNat : Cost)) / scalarOrder ≤ ((2 : Cost)^250)⁻¹ := by
  rw [← one_div, ENNReal.div_le_iff (by norm_num [scalarOrder]) (by finiteness)]
  rw [one_div,mul_comm _ (scalarOrder : Cost),← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by norm_num) (.inr (ENNReal.natCast_ne_top _))]
  cases pm <;> norm_num [scalarOrder]

theorem available {X : Type} (p : Law X) (E : X → Prop)
    (small : probability p (fun x => ¬ E x) ≤ ((2 : Cost)^250)⁻¹) :
    ∃ x, possible p x ∧ E x :=
  live_of_failure _ _ (lt_of_le_of_lt small (ENNReal.inv_lt_one.mpr (by norm_num)))

theorem bbs :
  ∀ (s : Showing) (m : Fin 6 → Nat) (nonce : Law s.N) (pm : Bool)
    {T : Type} (audit : Law T) (out : T → s.Observation)
    (bad : Fin (16 + 3*pm.toNat) → T → Prop) (wide : T → Prop),
    s.bbsGuards m nonce pm audit out bad wide →
    probability (s.run m nonce) (fun z => ¬ Wallet.success m s.valid z) ≤
      ((2 : Cost)^250)⁻¹ ∧ ∃ z, possible (s.run m nonce) z ∧ Wallet.success m s.valid z := by
  intro s m nonce pm T audit out bad wide h
  obtain ⟨eq,fail,small,two⟩ := h
  have bound : probability (s.run m nonce) (fun z => ¬ Wallet.success m s.valid z) ≤
      ((2 : Cost)^250)⁻¹ := by
    refine le_trans ?_ (numerical pm)
    unfold probability
    rw [← (show _ =ᵈ _ from eq).prEvent_eq,prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ fail) ?_
    refine le_trans (prEvent_or_le _ _ _) ?_
    refine (add_le_add two ((prEvent_exists_le _ bad).trans (Finset.sum_le_sum (fun i _ => small i)))).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_mul,div_eq_mul_inv]
    exact le_of_eq (by ring)
  exact ⟨bound,available _ _ bound⟩

end CredProofs.Security.Honest.Guards

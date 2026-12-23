import CredProofs.Security.Honest.Guards
import CredProofs.Schemes.HonestCores

/-! App. C. Account independently for the nonzero holder and each commitment point, at arbitrary vector width. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Prepared
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest Lemmas.Probability.Rate Lemmas.Probability.Events
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G]

omit [Fintype F] in
theorem forbidden (D H : G) (nz : H ≠ 0) (full : ∀ y : G, ∃ a : F, a • H = y) :
    ∃ b : F, ∀ x : F, D + x • H ≠ 0 ↔ x ≠ b := by
  obtain ⟨b,hb⟩ := full (-D)
  refine ⟨b,fun x => not_congr ?_⟩
  rw [add_comm,← eq_neg_iff_add_eq_zero,← hb,← sub_eq_zero,← sub_smul,smul_eq_zero]
  simp [nz,sub_eq_zero]

theorem point (field : Law F) (D H : G) (u : uniform field)
    (nz : H ≠ 0) (full : ∀ y : G, ∃ a : F, a • H = y) :
    probability field (fun a => D + a • H ≠ 0) = 1 - (Fintype.card F : Cost)⁻¹ := by
  obtain ⟨b,hb⟩ := forbidden D H nz full
  exact (pointwise field _ _ (fun x _ => hb x)).trans (Guards.rate field u b)

theorem commitments {n : Nat} (field : Law F) (g h : G) (m : Fin n → F) (u : uniform field)
    (nz : h ≠ 0) (full : ∀ y : G, ∃ a : F, a • h = y) :
    probability (vector field n) (fun ρ => ∀ i, m i • g + ρ i • h ≠ 0) =
      (1 - (Fintype.card F : Cost)⁻¹)^n :=
  each field (fun i a => m i • g + a • h ≠ 0) _ fun i => point field (m i • g) h u nz full

theorem holder (field : Law F) (v : F) (H : G) (u : uniform field) (nz : H ≠ 0) :
    probability field (fun t => (v+t) • H ≠ 0) = 1 - (Fintype.card F : Cost)⁻¹ := by
  refine (pointwise field _ _ ?_).trans (Guards.rate field u (-v))
  intro t _
  simp [smul_eq_zero,nz,add_comm v,eq_neg_iff_add_eq_zero]

theorem prepared_rate :
  ∀ {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G]
    {n : Nat} (field : Law F) (H g h : G) (v : Fˣ) (m : Fin n → F),
    1 < Fintype.card F → uniform field → H ≠ 0 → h ≠ 0 →
    (∀ y : G, ∃ a : F, a • h = y) →
    probability (prepared field H g h v m) id =
      (1 - (Fintype.card F : Cost)⁻¹)^(n+1) := by
  intro F G _ _ _ _ n field H g h v m _ u Hnz hn full
  rw [pow_succ']
  refine (contingent _ _ _ (fun t => (v.val+t) • H ≠ 0) ((1 - (Fintype.card F : Cost)⁻¹)^n) ?_).trans
    (by rw [holder field v.val H u Hnz])
  intro t _
  by_cases ok : (v.val+t) • H ≠ 0
  · rw [fee_true ok,one_mul]
    refine Eq.trans ?_ (commitments field g h m u hn full)
    apply decide_at
    intro ρ _ z hz
    have e := eq_of_mem_support_pure _ hz
    subst z
    exact and_iff_right ok
  · rw [fee_false ok,zero_mul]
    apply prEvent_eq_zero_of_forall_mem_support
    intro z hz
    simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨ρ,_,rfl⟩ := hz
    exact fun e => ok e.1

end CredProofs.Security.Honest.Prepared

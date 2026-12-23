import CredProofs.Security.Issuer.Supply
import CredProofs.Lemmas.Probability.Events

/-! §VII.C. Compare the extra signed row with the independent pre-switch candidate. No adaptive view contains the returned signature. -/
namespace CredProofs.Security.Issuer.Extra
open OracleComp ENNReal Schemes Primitives

open Lemmas.Probability.Expectation Lemmas.Probability.Events

theorem extra :
  ∀ {F G : Type} [Zero G] (r : Nat) (b : BBS.Auxiliary F G)
    (prior : Law (Option (Fin 6 → F))),
    0 < r → b.eligible r → b.bad prior ≤ 3 / r := by
  intro F G _ r b prior _ eligible
  let p := (do
    let m ← b.vector
    let sig ← b.sign m
    return (m,sig,← prior))
  have deny : probability p (fun z => z.2.1 = none) ≤ 2 / r := by
    refine Lemmas.Probability.Bind.prob_bind_le b.vector _ _ _ (fun m hm => ?_)
    apply le_trans _ (eligible.2.1 m hm)
    rw [bind_probability]
    apply le_of_eq
    refine Eq.trans ?_ (charge (b.sign m) (· = none))
    apply congrArg (mean (b.sign m))
    funext a
    by_cases h : a = none
    · simp [h,probability,fee]
    · simp [h,probability,fee]
  have equal : probability p (fun z => z.2.2 = some z.1) =
      probability (do let q ← prior; let m ← b.vector; return (q,m))
        (fun z => z.1 = some z.2) := by
    let proj := fun z : (Fin 6 → F) × Option (G × F) × Option (Fin 6 → F) => (z.2.2,z.1)
    have law : proj <$> p =ᵈ (do let q ← prior; let m ← b.vector; return (q,m)) := by
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap b.vector prior (fun m q => pure (q,m)))
      simp only [p,map_bind,map_pure,proj]
      exact EvalDistEq.bind_right _ fun m => EvalDistEq.bind_const _ _
    have h := law.prEvent_eq (fun z => z.1 = some z.2)
    rw [prEvent_map] at h
    exact h
  have matchFee : probability p (fun z => z.2.2 = some z.1) ≤ (r : Cost)⁻¹ := by
    rw [equal]
    apply Lemmas.Probability.Bind.prob_bind_le
    rintro (_|m) _
    · simp [probability]
    · simpa [probability,eq_comm] using eligible.2.2 m
  have E : 2 / (r : Cost) + (r : Cost)⁻¹ = 3 / (r : Cost) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  exact (prEvent_or_le p _ _).trans ((add_le_add deny matchFee).trans_eq E)

end CredProofs.Security.Issuer.Extra

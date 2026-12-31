import CredProofs.Schemes.Registration.Bbs
import CredProofs.Security.Issuer.Extra
import CredProofs.Lemmas.Probability.Separated

/-! §VII.B–C, App. D.E. The concrete Bbs registration satisfies the common
    decomposition at every permitted key, with the original sampling law. -/
namespace CredProofs.Security.Issuer.BbsRegistration
open OracleComp ENNReal Schemes Primitives
open Lemmas.Probability.Bind Lemmas.Probability.Expectation Lemmas.Probability.Events

section
variable {R : Type} (r : Nat)

theorem on_row {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (b : BBS.Auxiliary F G) (vec : R → Fin 6 → F) (pack : (Fin 6 → F) → R)
    (test : List R → Prop) (log : List R) (candidate : Option (Fin 6 → F))
    (small : probability b.vector (fun m => BBS.coincidence m candidate) ≤ (r : Cost)⁻¹)
    (h : b.eligible r) (round : ∀ m, possible b.vector m → vec (pack m) = m)
    (keep : ∀ q, ¬ BBS.coincidence (vec q) candidate → test (q::log)) :
    probability (b.report (fun x => pure x)) (fun z =>
      ¬succeeds (fun a : Option R × (G × G) => test (a.1.toList ++ log))
        (z.1.map (fun v => (z.2.head?.map pack,v)))) ≤ 3 / r := by
  refine le_trans (prob_bind_le_bad_add b.vector _ (fun m => BBS.coincidence m candidate) _ (2/r) ?_) ?_
  · intro m hm good
    refine le_trans ?_ (h.2.1 m hm)
    rw [prEvent_bind_eq_tsum,probability,prEvent_eq_tsum_ite]
    apply tsum_le_tsum
    intro sig
    cases sig with
    | none =>
      simp only [ite_true]
      exact mul_le_of_le_one_right' (prEvent_le_one _)
    | some a =>
      have hit := keep (pack m) (by rwa [round m hm])
      simp only [pure_bind,reduceCtorEq,ite_false]
      refine le_of_eq (mul_eq_zero_of_right _ (prEvent_eq_zero_of_forall_mem_support _ _ ?_))
      intro z hz h
      rw [eq_of_mem_support_pure _ hz] at h
      exact h ⟨_,rfl,hit⟩
  · have eq : (r : Cost)⁻¹ + 2 / r = 3/r := by simp only [div_eq_mul_inv]; ring
    exact (add_le_add small le_rfl).trans eq.le

end

theorem realized : Provider.bbsDecomposes := by
  intro K I Row Out F G H D _ _ _ _ _ _ _ _ sk field h pair P Q Y domain publicKey vec pack read p k r adm fit sup
  have eq := fit.1
  subst p
  specialize sup rfl
  let B := Relations.messageBase P Q Y (domain (Relations.bbsKey h (sk k)))
  let b := BBS.supply field B (sk k).val
  let attempt := fun m => (fun a : Option (G × F) =>
    a.map (fun v => (some (pack m),BBS.linked b.numerator m v))) <$> b.sign m
  let hit := fun y m => BBS.coincidence m ((read y).getLeft?.map fun z => vec z.1)
  refine Or.inr ⟨rfl,Fin 6 → F,b.vector,attempt,hit,?_,?_,sup.2.2,?_⟩
  · change ((fun z => z.1.map (fun v => (z.2.head?.map pack,v))) <$>
      b.report (fun pair => pure pair)) = _
    rw [BBS.Auxiliary.report,map_bind]
    congr 1
    funext m
    rw [map_bind]
    unfold attempt
    rw [map_eq_bind_pure_comp]
    congr 1
    funext sig
    cases sig <;> simp
  · intro m hm
    dsimp only [attempt]
    rw [probability,prEvent_map]
    refine le_trans (prob_mono _ ?_) (sup.1.2.1 m hm)
    intro a _ ha
    cases a with
    | none => rfl
    | some _ => contradiction
  · intro m hm row d hout log out good win
    change possible (attempt m) (some (row,d)) at hout
    dsimp only [attempt] at hout
    rw [possible,support_map] at hout
    obtain ⟨sig,_,hs⟩ := hout
    cases sig with
    | none => contradiction
    | some a =>
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hs
      rw [← hs.1]
      cases hr : read out with
      | inl pair =>
        have round := (sup.2.1 m hm).1
        simp [Provider.bbs,Alternatives.bundled,Fin.exists_fin_succ,hr,hit,
          BBS.coincidence,round] at win good ⊢
        exact ⟨win.1,Ne.symm (good pair.1 pair.2.1 pair.2.2 rfl),win.2⟩
      | inr alternative =>
        cases alternative <;>
          simp [Provider.bbs,Alternatives.bundled,Fin.exists_fin_succ,hr] at win ⊢ <;>
          exact win

end CredProofs.Security.Issuer.BbsRegistration

import CredProofs.Schemes.Installation
import CredProofs.Security.Issuer.Extra
import CredProofs.Lemmas.Probability.Separated

/-! §VII.B–C. Inserting a successful sample before the other rows. Test coincidence against a fixed earlier output. -/
namespace CredProofs.Security.Issuer.Prepended
open OracleComp ENNReal Schemes Primitives

open Lemmas.Probability.Bind Lemmas.Probability.Expectation Lemmas.Probability.Events
variable {K I R Y S D : Type} (rule : Provider K I R Y S D)
  (p : Profile) (k : K) (r : Nat) (adm : R → Prop)

noncomputable def feeAux (p : Profile) (r : Nat) : Cost :=
  if p = Profile.bbs then 3 / r else 0

def lost (log : List R) (y : Y) (a : Option (Option R × D)) : Prop :=
  ¬ succeeds (fun z => rule.win k (z.1.toList ++ log) y) a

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

theorem loss (fit : rule.fits p)
    (sup : p = .bbs → rule.supplied k r adm)
    (log : List R) (out : Y) (win : rule.win k log out) :
    probability (rule.auxiliary k) (lost rule k log out) ≤ feeAux p r := by
  cases rule with
  | ps =>
    have eq := fit.1
    subst p
    simp [Provider.auxiliary,lost,probability,succeeds,win]
  | sharp =>
    simp [Provider.auxiliary,lost,probability,succeeds,win]
  | bbs sk d h pair P Q Y dom pk vec pack read =>
    have eq := fit.1
    subst p
    specialize sup rfl
    let B := Relations.messageBase P Q Y (dom (Relations.bbsKey h (sk k)))
    let b := BBS.supply d B (sk k).val
    rw [probability,Provider.auxiliary,prEvent_map]
    simp only [feeAux,ite_true]
    refine on_row r b vec pack (fun rows =>
      (Provider.bbs sk d h pair P Q Y dom pk vec pack read).win k rows out) log
      ((read out).getLeft?.map fun z => vec z.1) (sup.2.2 out) sup.1
      (fun m hm => (sup.2.1 m hm).1) ?_
    intro q good
    cases hr : read out with
    | inl pair =>
      simp [Provider.win,Residuals.bundled,Provider.tests,Fin.exists_fin_succ,hr,
        BBS.coincidence] at win good ⊢
      exact ⟨win.1,good,win.2⟩
    | inr alternative =>
      cases alternative <;>
        simp [Provider.win,Residuals.bundled,Provider.tests,Fin.exists_fin_succ,hr] at win ⊢ <;>
        exact win

end CredProofs.Security.Issuer.Prepended

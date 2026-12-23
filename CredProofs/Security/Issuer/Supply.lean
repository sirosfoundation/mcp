import CredProofs.Security.Issuer.Refusal
import CredProofs.Schemes.Visible
import CredProofs.Schemes.Relations
import CredProofs.Lemmas.Probability.Bind

/-! §VII.B. The auxiliary signing request has one random free coordinate and an admitted nonzero message base. -/
namespace CredProofs.Security.Issuer.Supply
open OracleComp ENNReal Schemes Primitives

open Schemes.BBS Lemmas.Probability.Bind
variable {F G : Type} [Field F] [AddCommGroup G] [DecidableEq G] [Module F G]

omit [Module F G] in
theorem selected_ok (B : (Fin 6 → F) → G) (u : F) :
    selected B u 1 ≠ 0 ∧ selected B u 2 ≠ 0 ∧ selected B u 3 = u := by
  unfold selected
  dsimp only
  split <;> exact ⟨one_ne_zero,one_ne_zero,rfl⟩

theorem nonzero (P Q : G) (Y : Fin 6 → G) (dom u : F) (hy : Y 0 ≠ 0) :
    let B := Relations.messageBase P Q Y dom
    B (selected B u) ≠ 0 := by
  let v := fun d : F => ![d,1,1,u,0,0]
  let B := Relations.messageBase P Q Y dom
  change B (if B (v 0) = 0 then v 1 else v 0) ≠ 0
  split
  next h =>
    intro h₁
    have same := add_left_cancel (show P + dom • Q + _ =
      P + dom • Q + _ from (show B (v 1) = B (v 0) from h₁.trans h.symm))
    conv_lhs at same => rw [Fin.sum_univ_succ]
    conv_rhs at same => rw [Fin.sum_univ_succ]
    have rest : (fun i : Fin 5 => v 1 i.succ • Y i.succ) =
        (fun i : Fin 5 => v 0 i.succ • Y i.succ) := by
      funext i
      fin_cases i <;> rfl
    rw [rest] at same
    have hd : (1 : F) • Y 0 = (0 : F) • Y 0 := add_right_cancel same
    exact hy (by simpa using hd)
  next h => exact h

theorem eligible :
  ∀ {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [DecidableEq G] [Module F G]
    (d : Law F) (P Q : G) (Y : Fin 6 → G) (dom x : F),
    uniform d → x ≠ 0 → Y 0 ≠ 0 →
    (BBS.supply d (Relations.messageBase P Q Y dom) x).eligible (Fintype.card F) := by
  intro F G _ _ _ _ _ _ d P Q Y dom x unif key hy
  let B := Relations.messageBase P Q Y dom
  have allowed (m) (hm : possible (selected B <$> d) m) : (m 1 ≠ 0 ∧ m 2 ≠ 0) ∧ B m ≠ 0 := by
    rw [possible,support_map] at hm
    obtain ⟨u,_,rfl⟩ := hm
    exact ⟨⟨(selected_ok B u).1,(selected_ok B u).2.1⟩,nonzero P Q Y dom u hy⟩
  refine ⟨allowed,fun m hm => (Refusal.bbs d B x _ unif key (allowed m hm).2).le,?_⟩
  intro m
  rw [← unif (m 3)]
  change probability (selected B <$> d) _ ≤ _
  unfold probability
  rw [prEvent_map]
  exact prEvent_mono _ _ _ fun u eq => (selected_ok B u).2.2.symm.trans (congrFun eq 3)

theorem sample [DecidableEq F] (B : (Fin 6 → F) → G) (x : F) (m : Fin 6 → F)
    (e : F) (a : G × F) (ok : response B x e m = some a) :
    Visible.linked x (linked B m a) := by
  unfold response at ok
  split at ok
  · contradiction
  next good =>
    have den : x+e ≠ 0 := fun h => good (.inr (.inr (.inl h)))
    have num : B m ≠ 0 := fun h => good (.inr (.inr (.inr h)))
    cases ok
    refine ⟨smul_ne_zero (inv_ne_zero den) num,?_⟩
    change B m - e • (x+e)⁻¹ • B m = x • (x+e)⁻¹ • B m
    rw [sub_eq_iff_eq_add,← add_smul,smul_inv_smul₀ den]

theorem supplier :
  ∀ {F G K : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
    [DecidableEq G] [Module F G] (d : Law F) (P Q : G) (Y : Fin 6 → G)
    (pk : F → K) (domain : K → Option F) (x : F),
    uniform d → x ≠ 0 → Y 0 ≠ 0 → BBS.totalDomain pk domain →
    ∃ dom, domain (pk x) = some dom ∧
      let a := BBS.supply d (Relations.messageBase P Q Y dom) x
      let run := a.report (fun pair => pure pair)
      a.eligible (Fintype.card F) ∧
      probability run (fun z => z.1 = none) ≤ 2 / Fintype.card F ∧
      ∀ z, possible run z →
        (z = (none,[])) ∨
        ∃ pair m, z = (some pair,[m]) ∧ possible a.vector m ∧
          a.admitted m ∧ Visible.linked x pair := by
  intro F G K _ _ _ _ _ _ d P Q Y pk domain x unif key hy total
  obtain ⟨dom,eq⟩ := Option.isSome_iff_exists.mp (total x key)
  let a := supply d (Relations.messageBase P Q Y dom) x
  have good := eligible d P Q Y dom x unif key hy
  refine ⟨dom,eq,good,?_,?_⟩
  · apply prob_bind_le
    intro m hm
    apply le_trans _ (good.2.1 m hm)
    unfold probability
    rw [prEvent_bind_eq_tsum,prEvent_eq_tsum_ite]
    apply le_of_eq
    refine tsum_congr fun z => ?_
    cases z <;> simp
  · intro z hz
    unfold possible Auxiliary.report at hz
    erw [mem_support_bind_iff] at hz
    obtain ⟨m,hm,hz⟩ := hz
    erw [mem_support_bind_iff] at hz
    obtain ⟨sig,hs,hz⟩ := hz
    cases sig with
    | none => exact .inl (eq_of_mem_support_pure _ hz)
    | some sig =>
      change some sig ∈ support (BBS.draw d (Relations.messageBase P Q Y dom) x m) at hs
      rw [draw,support_map] at hs
      obtain ⟨e,_,h⟩ := hs
      simp only [pure_bind] at hz
      exact .inr ⟨_,m,eq_of_mem_support_pure _ hz,hm,(good.1 m hm).1,sample _ x _ e _ h⟩

end CredProofs.Security.Issuer.Supply

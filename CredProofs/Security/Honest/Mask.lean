import CredProofs.Security.Honest.Prepared
import CredProofs.Security.Predicates.Polynomial

/-! App. C. The first independent coefficient makes the mask point uniform conditionally on the other one. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Mask
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest Lemmas.Probability.Rate Lemmas.Probability.Independent
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

theorem first (g h scope : G) (z : F) (mask witness : Pseudonym.Open F) (c : F) :
    let (C,nym) := Pseudonym.image g h scope z witness
    Pseudonym.first g h scope z C nym (Pseudonym.respond mask witness c) =
      Pseudonym.image g h scope z mask := by
  let L := Predicates.Polynomial.representation g h scope z
  change L (mask + c • witness) - c • L witness = L mask
  rw [map_add,map_smul,add_sub_cancel_right]

theorem mask [Fintype F] (g h scope : G) (z : F) (field : Law F)
    (u : uniform field) (nz : scope ≠ 0) :
    probability (masks field) (fun a => (Pseudonym.image g h scope z a).2 ≠ 0) =
      1 - (Fintype.card F : Cost)⁻¹ := by
  let pair : Law (F × F) := do return (← field,← field)
  let rest := independent 1 (X:=fun _ => F × F) (fun _ => pair)
  let join := fun (y : Fin 1 → F × F) (x : F × F) => Fin.cases (motive:= fun _ => F × F) x y
  have sw : masks field =ᵈ (do let y ← rest; let x ← pair; return join y x) := by
    conv_lhs => unfold masks; rw [draw_succ]
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact EvalDistEq.bind_bind_swap _ _ _
  unfold probability
  rw [sw.prEvent_eq]
  apply toss
  intro y _
  change probability (pair >>= _) _ = _
  unfold pair
  rw [bind_assoc]
  refine Eq.trans ?_ (Guards.rate field u (-(z*(y 0).1)))
  apply decide_at
  intro a _ t ht
  simp only [possible,bind_assoc,pure_bind,mem_support_bind_iff,mem_support_pure_iff] at ht
  obtain ⟨b,_,rfl⟩ := ht
  change (a+z*(y 0).1) • scope ≠ 0 ↔ _
  simp [smul_eq_zero,nz,eq_neg_iff_add_eq_zero]

theorem accepts (g h scope base : G) (z : F) (mask witness : Pseudonym.Open F) (w : Word)
    (ok : Pseudonym.valid scope base (Pseudonym.image g h scope z witness).2) :
    let (C,nym) := Pseudonym.image g h scope z witness
    let play := Pseudonym.respond mask witness
    Pseudonym.first g h scope z C nym (play 0) =
      Pseudonym.first g h scope z C nym (play (decode w)) ∧
    ((Pseudonym.image g h scope z mask).2 ≠ 0 →
      Pseudonym.accepts decode w g h scope base z C nym (play (decode w))) := by
  have hw := first g h scope z mask witness (decode w)
  refine ⟨(first _ _ _ _ _ _ _).trans hw.symm,fun good => ⟨ok,?_,rfl⟩⟩
  exact (congrArg Prod.snd hw).trans_ne good

end CredProofs.Security.Honest.Mask

import CredProofs.Security.Honest.Points

/-! App. C. Reconstruct the BBS prefix and the pairing decision from an actual issued signature. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.BBSPoints
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest
variable {F G H T : Type} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H] [AddCommGroup T] [Module F T] {n : Nat}

theorem issued [DecidableEq F] [DecidableEq G] (d : Law F)
    (M : (Fin 6 → F) → G) (x : Fˣ) (m : Fin 6 → F) (sig : G × F)
    (hs : possible (BBS.draw d M x.val m) (some sig)) :
    (x.val + sig.2) • sig.1 = M m := by
  rw [possible,BBS.draw,support_map] at hs
  obtain ⟨z,_,e⟩ := hs
  dsimp only [BBS.response] at e
  split at e
  · contradiction
  · rename_i ok
    simp only [not_or] at ok
    cases e
    exact smul_inv_smul₀ ok.2.2.1 _

theorem verify (e : G → H → T) (bp : H) (key : Fˣ)
    (M : (Fin 6 → F) → G) (v : Fin 6 → F) (sig : G × F) (i j : Fˣ)
    (lin : bilinear (F:=F) e) (nz : M v ≠ 0) (issued : (key.val + sig.2) • sig.1 = M v) :
    let (a,b,t) := Randomization.points (M v) sig i j
    a ≠ 0 ∧ b ≠ 0 ∧ t ≠ 0 ∧ Relations.bbsCheck e bp (Relations.bbsKey bp key) M v sig ∧
      e a (Relations.bbsKey bp key) = e b bp := by
  obtain ⟨sn,na,nb,nt,h⟩ := Points.correct key _ sig i j nz issued
  refine ⟨na,nb,nt,⟨sn,?_⟩,?_⟩
  · rw [Relations.bbsKey,← add_smul,← issued,(lin.2 _ _ _).1,(lin.2 _ _ _).2]
  · rw [h,Relations.bbsKey,(lin.2 _ _ _).2,(lin.2 _ _ key.val).1]

theorem address (g h P Q : G) (Y : Fin 6 → G) (dom : F) (v : Fin 6 → F)
    (pos : Fin n → Fin 5) (sig : G × F) (i j : Fˣ) (ρ : Fin n → F)
    (mask : BBS.Response F n) (c : F) :
    let Md := P + dom • Q + v 0 • Y 0
    let C := Relations.commitments g h (fun k => (pos k).succ) v ρ
    let (a,b,t) := Randomization.points (Relations.messageBase P Q Y dom v) sig i j
    let addr := fun q => BBS.reconstruct g h Md (fun k => Y k.succ) pos C a b t q
      (BBS.respond mask sig.2 i j (fun k => v k.succ) ρ q)
    addr c = addr 0 := by
  dsimp only [BBS.reconstruct,BBS.respond,Randomization.points]
  simp only [zero_smul,add_zero,zero_add,sub_zero]
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun k => ?_))
  · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    module
  · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,neg_smul,
      inv_smul_smul₀ j.ne_zero,Relations.messageBase]
    rw [Fin.sum_univ_succ (n := 5) (fun k => v k • Y k)]
    module
  · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Relations.commitments]
    module

end CredProofs.Security.Honest.BBSPoints

import CredProofs.Schemes.HonestCores
import CredProofs.Lemmas.Algebra

/-! App. C. Verify the actual issued pair and the randomized presentation at every mask and word. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Pairing
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest
variable {F G H T : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
  [AddCommGroup T] [Module F T] {n : Nat}
  (e : G → H → T) (bp : H) (key : F × (Fin 6 → F)) (v : Fin 6 → F)

theorem signed (coin : Fˣ) (base : G) (nz : base ≠ 0) (lin : bilinear (F:=F) e) :
    let a := coin.val • base
    Relations.psCheck e bp (Relations.psKey bp key) v
      (a,(key.1 + ∑ j, v j * key.2 j) • a) := by
  refine ⟨smul_ne_zero coin.ne_zero nz,?_⟩
  let a := coin.val • base
  change e a (key.1 • bp + ∑ j, v j • key.2 j • bp) =
    e ((key.1 + ∑ j, v j * key.2 j) • a) bp
  simp only [← mul_smul,← Finset.sum_smul,← add_smul]
  rw [(lin.2 a bp (key.1 + ∑ j, v j * key.2 j)).2,(lin.2 a bp (key.1 + ∑ j, v j * key.2 j)).1]

theorem represent (a : G) (pk : H × (Fin 6 → H)) (g h : G) (pos : Fin n → Fin 6)
    (b u : PS.Response F n) (c : F) (lin : bilinear (F:=F) e) :
    PS.image e bp pk g h a pos (u + c • b) =
      PS.image e bp pk g h a pos u + c • PS.image e bp pk g h a pos b := by
  refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
  · simp only [PS.image,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,Finset.sum_add_distrib,
      ← Finset.smul_sum,lin.1,(lin.2 _ _ _).2]
    module
  · simp only [PS.image,Relations.commitments,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    module

theorem randomized (g h : G) (pos : Fin n → Fin 6) (sig : G × G) (r : Fˣ)
    (z : F) (ρ : Fin n → F) (mask : PS.Response F n) (c : F)
    (lin : bilinear (F:=F) e) (valid : Relations.psCheck e bp (Relations.psKey bp key) v sig)
    (issued : sig.2 = (key.1 + ∑ j, v j * key.2 j) • sig.1) :
    let pk := Relations.psKey bp key
    let (a,b) := PS.blind sig r z
    let addr := fun x => PS.reconstruct e bp pk g h a b pos (v 0)
      (Relations.commitments g h pos v ρ) x (mask + x • (v,z,ρ))
    a ≠ 0 ∧ addr c = addr 0 := by
  let pk := Relations.psKey bp key
  let a := (PS.blind sig r z).1
  let b := (PS.blind sig r z).2
  let k := key.1 + ∑ j, v j * key.2 j
  have E (w : G) : e w (pk.1 + ∑ j, v j • pk.2 j) = k • e w bp := by
    simp only [pk,k,Relations.psKey,← mul_smul,← Finset.sum_smul,← add_smul,(lin.2 _ _ _).2]
  have target : PS.image e bp pk g h a pos (v,z,ρ) =
      (e b bp - e a pk.1,v 0,Relations.commitments g h pos v ρ) := by
    refine Prod.ext ?_ rfl
    change e a (∑ j, v j • pk.2 j) + z • e a bp = e b bp - e a pk.1
    rw [eq_sub_iff_add_eq,add_right_comm,add_comm (e a (∑ j, v j • pk.2 j)),← lin.1,E]
    change sig.2 = k • sig.1 at issued
    dsimp only [a,b,PS.blind]
    rw [issued,← add_smul k z sig.1,(lin.2 _ _ _).1,(lin.2 _ _ _).1,(lin.2 _ _ _).1]
    module
  refine ⟨smul_ne_zero r.ne_zero valid.1,?_⟩
  change PS.image e bp pk g h a pos (mask + c • (v,z,ρ)) -
    c • (e b bp - e a pk.1,v 0,Relations.commitments g h pos v ρ) =
    PS.image e bp pk g h a pos (mask + (0 : F) • (v,z,ρ)) -
    (0 : F) • (e b bp - e a pk.1,v 0,Relations.commitments g h pos v ρ)
  rw [represent e bp a pk g h pos (v,z,ρ) mask c lin,target,add_sub_cancel_right,
    zero_smul,add_zero,zero_smul,sub_zero]

end CredProofs.Security.Honest.Pairing

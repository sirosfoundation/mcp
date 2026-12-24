import CredProofs.Security.Honest.Pairing

/-! App. C. The two blinded signing equations and the keyed holder and validity challenges. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Points
open OracleComp ENNReal Schemes Primitives

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : Nat}

theorem correct (x : Fˣ) (z : G) (sig : G × F) (i j : Fˣ)
    (nz : z ≠ 0) (issued : (x.val + sig.2) • sig.1 = z) :
    let (a,b,t) := Randomization.points z sig i j
    sig.1 ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ t ≠ 0 ∧ b = x.val • a := by
  have good : sig.1 ≠ 0 := by
    intro bad
    exact nz (by rw [← issued,bad,smul_zero])
  have ha := smul_ne_zero (mul_ne_zero i.ne_zero j.ne_zero) good
  have hb : i.val • j.val • z - sig.2 • (i.val*j.val) • sig.1 =
      x.val • (i.val*j.val) • sig.1 := by rw [← issued]; module
  exact ⟨good,ha,hb.trans_ne (smul_ne_zero x.ne_zero ha),smul_ne_zero j.ne_zero nz,hb⟩

theorem first (H : G) (s mask p : F) :
    let f := fun c : F => Keyed.holderFirst H (s • H) c (ScalarMask.response mask s c).2
    f p = f 0 := by
  dsimp only [Keyed.holderFirst,ScalarMask.response,smul_eq_mul]
  module

theorem second (B H g h : G) (Y : Fin 6 → G) (s : F) (m : Fin 6 → F)
    (pos : Fin n → Fin 6) (sig : G × F) (i j : Fˣ) (t : F)
    (ρ : Fin n → F) (mask : Keyed.Response F n) (q : F) :
    let (a,b,d) := Randomization.points (Keyed.numerator B Y (s • H) m) sig i j
    let f := fun c : F => Keyed.reconstruct B H g h Y pos a b d ((s+t) • H)
      (m 0) (Relations.commitments g h pos m ρ) c
      (ScalarMask.response mask (sig.2,i.val,j.val⁻¹,t,m,ρ) c).2
    f q = f 0 := by
  dsimp only [Keyed.reconstruct,ScalarMask.response,Randomization.points]
  simp only [zero_smul,add_zero,sub_zero]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun k => ?_)))
  · simp only [Prod.fst_sub,Prod.smul_fst,Prod.fst_add,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    module
  · simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.fst_add,Prod.snd_add,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,Finset.sum_add_distrib,
      ← Finset.smul_sum,inv_smul_smul₀ j.ne_zero,Keyed.numerator]
    module
  · simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.fst_add,Prod.snd_add,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,add_sub_cancel_right]
  · simp only [Prod.snd_sub,Prod.smul_fst,Prod.fst_add,Prod.snd_add,Prod.smul_snd,
      Relations.commitments,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    module

end CredProofs.Security.Honest.Points

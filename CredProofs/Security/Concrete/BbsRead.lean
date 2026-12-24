import CredProofs.Security.Concrete.BbsLinear

/-! §VII.B. The typed public reader checks the actual pair, including both exceptional outcomes. Only an authenticated output uses log freshness. -/
namespace CredProofs.Security.Concrete.BbsRead
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.BbsPort
variable (s : Config G H T N D)
open Concrete.BbsLinear Concrete.PublicScore

theorem decoded_row (f : Header H N D G) (a b d : G) (r : Response)
    (eq : relation s a d r = target s f b) :
    r.1 • a + r.2.1 • d = -b ∧
    num s f.context (Registration.prepend f.disclosed r.2.2.2.1) = -(r.2.2.1 • d) ∧
    commits s.toSetup (Registration.prepend f.disclosed r.2.2.2.1) r.2.2.2.2 = f.commitments := by
  obtain ⟨eq₁,eq₂,eq₃⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  refine ⟨eq₁,?_,?_⟩
  · change r.2.2.1 • d + (∑ j : Fin 5, r.2.2.2.1 j • s.Y j.succ) = -known s f at eq₂
    unfold num Relations.messageBase
    rw [Fin.sum_univ_succ]
    simp only [Registration.prepend,Fin.cons_zero,Fin.cons_succ]
    unfold known at eq₂
    rw [← add_assoc,← neg_eq_iff_eq_neg.mpr eq₂]
    abel
  · refine Eq.trans ?_ eq₃
    funext j
    simp only [commits_unfold,Relations.commitments,← coords,Registration.prepend,Fin.cons_succ]

theorem check (f : Header H N D G) (p : Body G) (r : Response)
    (ha : p.a ≠ 0) (pair : pairing s p.a f.context = pairing s p.b s.bp)
    (eq : relation s p.a p.d r = target s f p.b) :
    linked (BbsPort.inputs s) f (unpack f.disclosed p.a r) := by
  obtain ⟨one,two,opens⟩ := decoded_row s f p.a p.b p.d r eq
  have E : s.e p.a (f.context + r.1 • s.bp) = -(r.2.1 • s.e p.d s.bp) := by
    unfold pairing at pair
    have mapped := congrArg (fun a => s.e a s.bp) one
    simp only [map_add,map_smul,map_neg,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.neg_apply] at mapped
    rw [map_add,pair,map_smul]
    rw [← neg_eq_iff_eq_neg.mpr mapped]
    abel
  dsimp only [unpack]
  split
  next hz =>
    refine ⟨p.a,ha,?_⟩
    rw [E,hz,zero_smul,neg_zero]
  next hn =>
    split
    next hz =>
      rw [hz,zero_smul,neg_zero] at two
      exact two
    next nz =>
      refine ⟨⟨smul_ne_zero (div_ne_zero nz hn) ha,?_⟩,rfl,opens⟩
      change s.e ((r.2.2.1 / r.2.1) • p.a) (f.context + r.1 • s.bp) =
        s.e (num s f.context (Registration.prepend f.disclosed r.2.2.2.1)) s.bp
      rw [two,map_neg,map_smul,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,
        LinearMap.smul_apply,E,smul_neg,← mul_smul,div_mul_cancel₀ _ hn]

theorem credential : PublicSlots.credential (BbsPort.inputs s) := by
  intro f p q u v h j first ne
  have a : verify s f p u := h
  have b : verify s f q v := j
  obtain ⟨av,_,nz,_,_,_,_,_,_,_,_,pair⟩ := a
  exact check s f p _ nz pair
    (decoded s f p q first (by rw [av,b.1]; exact ne))
end

end CredProofs.Security.Concrete.BbsRead

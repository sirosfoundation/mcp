import CredProofs.Security.Concrete.SharpLinear

/-! App. D.E. Credential equations from both compatible siblings. Preserve the two exceptional branches of the registered test. -/
namespace CredProofs.Security.Concrete.SharpCore
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.NativeRead Concrete.Wiring Schemes.Readers
open Concrete.SharpLinear

abbrev Piece (G : Type) := Residuals.Candidate Fr G

def convert : Readout Fr G 6 2 → Residuals.Core Fr G
  | .inl (tag,e,h,m,ρ) => .inl ⟨tag,e,h,m,openAt m ρ⟩
  | .inr z => .inr z

def recover (p q v : Packet G N D) :=
  convert (readCore p.body.a p.holder q.holder p.validity v.validity)

def authenticated (x : Fr) (p : Packet G N D) (a : Piece G) : Prop :=
  a.tag ≠ 0 ∧ x+a.exponent ≠ 0 ∧
  (x+a.exponent) • a.tag = Keyed.numerator s.B s.Y (a.holder • s.H) a.values ∧
  a.values 0 = p.header.disclosed ∧
  ∃ ρ, a.openings = openAt a.values ρ ∧ commits s.toSetup a.values ρ = p.header.commitments

def holds (x : Fr) (p : Packet G N D) : Residuals.Core Fr G → Prop
  | .inl a => authenticated s x p a
  | .inr (.inl y) => y • s.U = x • s.U
  | .inr (.inr (h,m)) => Keyed.numerator s.B s.Y (h • s.H) m = 0

theorem factors (x : Fr) (p : Packet G N D) (u : Fr) (r : Response)
    (key : p.body.b = x • p.body.a)
    (h : u • s.H = p.body.blinded)
    (eq : representation s p.body r = target s p.header p.body) :
    (x + r.1) • p.body.a = r.2.1 • p.body.d ∧
    Keyed.numerator s.B s.Y ((u-r.2.2.2.1) • s.H) r.2.2.2.2.1 = r.2.2.1 • p.body.d ∧
    r.2.2.2.2.1 0 = p.header.disclosed ∧
    commits s.toSetup r.2.2.2.2.1 r.2.2.2.2.2 = p.header.commitments := by
  simp only [representation,LinearMap.coe_mk,AddHom.coe_mk,target,Prod.mk.injEq] at eq
  obtain ⟨a,b,c,d⟩ := eq
  refine ⟨?_,?_,c,d⟩
  · rw [add_smul,← key,← a,neg_smul]
    abel
  · unfold Keyed.numerator
    rw [sub_smul,h]
    have z := congrArg (fun z => z - r.2.2.2.1 • s.H + ∑ j, r.2.2.2.2.1 j • s.Y j) b
    calc
      _ = _ := show _ = s.B + p.body.blinded - r.2.2.2.1 • s.H +
          ∑ j, r.2.2.2.2.1 j • s.Y j from by abel
      _ = _ := by rw [← z]; abel

theorem sound (x : Fr) (p q v : Packet G N D) (a : p.body.a ≠ 0) (d : p.body.d ≠ 0)
    (key : p.body.b = x • p.body.a)
    (ha : address s p 0 = address s q 0) (hb : address s p 1 = address s v 1)
    (na : p.holder.1 ≠ q.holder.1) (nb : p.validity.1 ≠ v.validity.1) :
    holds s x p (recover p q v) := by
  obtain ⟨f,g,disc,op⟩ := factors s x p _ _ key (holder s p q ha na) (validity s p v hb nb)
  unfold recover readCore
  generalize diff p.validity v.validity = r at *
  let h := diff p.holder q.holder - r.2.2.2.1
  change holds s x p (convert (if r.2.1 = 0 then .inr (.inl (-r.1))
    else if r.2.2.1 = 0 then .inr (.inr (h,r.2.2.2.2.1))
    else .inl ((r.2.2.1/r.2.1) • p.body.a,r.1,h,r.2.2.2.2.1,r.2.2.2.2.2)))
  split
  next hz =>
    rw [hz,zero_smul] at f
    have e := (smul_eq_zero.mp f).resolve_right a
    have eq : -r.1 = x := (eq_neg_of_add_eq_zero_left e).symm
    exact congrArg (fun y : Fr => y • s.U) eq
  next n =>
    split
    next hz =>
      rw [hz,zero_smul] at g
      exact g
    next nz =>
      refine ⟨smul_ne_zero (div_ne_zero nz n) a,?_,?_,disc,_,rfl,op⟩
      · intro bad
        rw [bad,zero_smul] at f
        exact smul_ne_zero n d f.symm
      · change (x+r.1) • ((r.2.2.1 / r.2.1) • p.body.a) = _
        rw [smul_comm,f,← mul_smul,div_mul_cancel₀ _ n]
        exact g.symm

end

end CredProofs.Security.Concrete.SharpCore

import CredProofs.Security.Concrete.RangeFrame

/-! App. D.A. Read the five values, both disclosed coordinates and both openings from actual holder and validity pairs. Preserve both exceptional cases. -/
namespace CredProofs.Security.Concrete.RangeCore
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Schemes.Readers

structure Piece (G : Type) where
  tag : G
  exponent : Fr
  holder : Fr
  values : Values
  rho : Pair

abbrev Core (G : Type) := Piece G ⊕ Fr ⊕ Fr × Values
abbrev Return (G : Type) := Core G × DateOnly.Output

def convert : Readout Fr G 5 2 → Core G
  | .inl (a,e,h,m,r) => .inl ⟨a,e,h,m,r⟩
  | .inr z => .inr z

def recover (p q v : Packet G N D d) :=
  convert (readCore p.body.a p.holder q.holder p.validity v.validity)

def authenticated (x : Fr) (p : Packet G N D d) (a : Piece G) : Prop :=
  a.tag ≠ 0 ∧ x+a.exponent ≠ 0 ∧
  (x+a.exponent) • a.tag = numerator s (a.holder • s.H) a.values ∧
  disclose a.values = p.header.disclosed ∧
  commits s a.values a.rho = p.header.commitments

def holds (x : Fr) (p : Packet G N D d) : Core G → Prop
  | .inl a => authenticated s x p a
  | .inr (.inl y) => y • s.U = x • s.U
  | .inr (.inr (h,m)) => numerator s (h • s.H) m = 0

theorem factors (x : Fr) (p : Packet G N D d) (u : Fr) (r : Response)
    (key : p.body.b = x • p.body.a)
    (h : u • s.H = p.body.blinded)
    (eq : representation s p.body r = target s p.header p.body) :
    (x + r.1) • p.body.a = r.2.1 • p.body.d ∧
    numerator s ((u-r.2.2.2.1) • s.H) r.2.2.2.2.1 = r.2.2.1 • p.body.d ∧
    disclose r.2.2.2.2.1 = p.header.disclosed ∧
    commits s r.2.2.2.2.1 r.2.2.2.2.2 = p.header.commitments := by
  simp only [representation,LinearMap.coe_mk,AddHom.coe_mk,target,Prod.mk.injEq] at eq
  obtain ⟨a,b,c,d⟩ := eq
  refine ⟨?_,?_,c,d⟩
  · rw [add_smul,← key,← a,neg_smul]
    abel
  · unfold numerator
    rw [sub_smul,h]
    have z := congrArg (fun z => z - r.2.2.2.1 • s.H + ∑ j, r.2.2.2.2.1 j • s.Y j) b
    calc
      _ = _ := show _ = s.B + p.body.blinded - r.2.2.2.1 • s.H +
          ∑ j, r.2.2.2.2.1 j • s.Y j from by abel
      _ = _ := by rw [← z]; abel

theorem sound (x : Fr) (p q v : Packet G N D d) (a : p.body.a ≠ 0) (hd : p.body.d ≠ 0)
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
      refine ⟨smul_ne_zero (div_ne_zero nz n) a,?_,?_,disc,op⟩
      · intro bad
        rw [bad,zero_smul] at f
        exact smul_ne_zero n hd f.symm
      · change (x+r.1) • ((r.2.2.1 / r.2.1) • p.body.a) = _
        rw [smul_comm,f,← mul_smul,div_mul_cancel₀ _ n]
        exact g.symm

end

end CredProofs.Security.Concrete.RangeCore

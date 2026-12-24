import CredProofs.Security.Concrete.RangeRun
import CredProofs.Security.Concrete.RangeMask

/-! App. E.C. For fixed reply words use an injective change on the actual random tape. The public builder uses the issuer point and ordered disclosures. The separate point identity consumes only U and H. -/
namespace CredProofs.Security.Concrete.RangePublic
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangeWallet

def blind (m : Values) (z : Fr) (ρ : Pair) : Pair := ρ + fun i => m (pos i) * z

def build (issuer : G) (disc : Pair) (n : N) (w : Words) (t : Tape d) : Packet G N D d :=
  let (⟨a,b⟩,x,r,u,v,l,y) := t
  let C := fun i => r i • s.h
  ⟨header s issuer n disc C,⟨a.val • s.U,a.val • issuer,b.val • s.U,x • s.H⟩,
    (decode (w 0),u),(decode (w 1),v),RangeMask.build s (C 1) l y (decode (w 2))⟩

def change (m : Values) (v : Frˣ) (e z : Fr) (a b : Frˣ) (w : Words) (t : Tape d) : Tape d :=
  let (⟨i,j⟩,x,ρ,u,r,l,y) := t
  ((i*(j*a),j*b),v.val+x,blind m z ρ,u + (decode (w 0) : Fr) • (v.val+x),
    r + (decode (w 1) : Fr) • (e,i.val,j.val⁻¹,x,m,ρ),
    l + RangeMask.offset s (m 3) z,y + RangeMask.responses s (m 3) (ρ 1) l (decode (w 2)))

omit [AddCommGroup G] [Module Fr G] in
theorem injective (m : Values) (v : Frˣ) (e z : Fr) (a b : Frˣ) (w : Words) :
    Function.Injective (change s m v e z a b w) := by
  rintro ⟨⟨i,j⟩,x,ρ,u,r,l,y⟩ ⟨⟨i',j'⟩,x',ρ',u',r',l',y'⟩ h
  simp only [change,Prod.mk.injEq,blind] at h
  obtain ⟨⟨hi,hj⟩,hx,hρ,hu,hr,hl,hy⟩ := h
  have := mul_right_cancel hj
  subst j'
  have := mul_right_cancel hi
  subst i'
  have := add_left_cancel hx
  subst x'
  have := add_right_cancel hρ
  subst ρ'
  have := add_right_cancel hl
  subst l'
  rw [add_right_cancel hu,add_right_cancel hr,add_right_cancel hy]

theorem packet (k : Frˣ) (m : Values) (v : Frˣ) (sig : G × Fr) (n : N)
    (w : Words) (t : Tape d) (a b : Frˣ) (z : Fr) (ha : a.val • s.U = sig.1)
    (hb : b.val • s.U = numerator s (v.val • s.H) m)
    (auth : (k.val + sig.2) • sig.1 = numerator s (v.val • s.H) m)
    (nz : numerator s (v.val • s.H) m ≠ 0) (rel : z • s.h = s.g)
    (ok : allowed s m) (valid : Valid s) :
    build s (k.val • s.U) (disclose m) n w (change s m v sig.2 z a b w t) =
      play s (k.val • s.U) m v sig n t w := by
  have he : (fun i => (blind m z t.2.2.1 i) • s.h) = commits s m t.2.2.1 := by
    funext i
    simp only [blind,Pi.add_apply,commits,add_smul,mul_smul,rel,add_comm]
  have hp :
      (⟨(t.1.1*(t.1.2*a)).val • s.U,(t.1.1*(t.1.2*a)).val • (k.val • s.U),
        (t.1.2*b).val • s.U,(v.val+t.2.1) • s.H⟩ : Body G) =
      let (x,y,z) := Randomization.points (numerator s (v.val • s.H) m) sig t.1.1 t.1.2
      ⟨x,y,z,(v.val+t.2.1) • s.H⟩ := by
    have eq := (Security.Honest.Points.correct k _ sig t.1.1 t.1.2 nz auth).2.2.2.2
    have left : (t.1.1*(t.1.2*a)).val • s.U = (t.1.1.val*t.1.2.val) • sig.1 := by
      rw [Units.val_mul,Units.val_mul,← mul_assoc,mul_smul,ha]
    have right : (t.1.1*(t.1.2*a)).val • (k.val • s.U) =
        (Randomization.points (numerator s (v.val • s.H) m) sig t.1.1 t.1.2).2.1 := by
      rw [smul_comm,left]
      exact eq.symm
    rw [right,left,Units.val_mul,mul_smul _ _ s.U,hb]
    rfl
  dsimp only [build,change,play]
  have date := RangeMask.repair s m (t.2.2.1 1) z t.2.2.2.2.2.1 t.2.2.2.2.2.2 (decode (w 2)) rel ok valid
  have hc : blind m z t.2.2.1 1 • s.h = m 3 • s.g + t.2.2.1 1 • s.h := congrFun he 1
  rw [he,hp,hc]
  exact congrArg (fun p => Packet.mk _ _ _ _ p) date

theorem fixed [DecidableEq G] (k : Frˣ) (m : Values) (v : Frˣ) (sig : G × Fr) (n : N)
    (w : Words) (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig)) :
    (fun t => play s (k.val • s.U) m v sig n t w) <$> draw (Tape d) =ᵈ
      build s (k.val • s.U) (disclose m) n w <$> draw (Tape d) := by
  obtain ⟨_,auth,nz⟩ := issued s k m v sig hs
  have tag : sig.1 ≠ 0 := by
    intro e
    exact nz (by rw [← auth,e,smul_zero])
  obtain ⟨z,hz⟩ := good.cyc s.g
  obtain ⟨a,ha⟩ := Representation.coordinate _ _ good.gen tag
  obtain ⟨b,hb⟩ := Representation.coordinate _ _ good.gen nz
  have h := (Uniform.permute _ (injective s m v sig.2 z a b w)).map
    (build s (k.val • s.U) (disclose m) n w)
  rw [← comp_map] at h
  have eq := funext (fun t => packet s k m v sig n w t a b z ha hb auth nz hz ok good.range)
  exact (show (build s (k.val • s.U) (disclose m) n w ∘
    change s m v sig.2 z a b w) = _ from eq) ▸ h
end

end CredProofs.Security.Concrete.RangePublic

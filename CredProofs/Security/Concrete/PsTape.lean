import CredProofs.Security.Concrete.PsReply
import CredProofs.Security.Concrete.FamilyTape
import CredProofs.Security.Concrete.Representation

/-! App. E. Replace the PS credential and the native components by visible samplers. The PS substitution is separately available for a fixed opening. -/
namespace CredProofs.Security.Concrete.PsTape
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.PsPort
variable (s : Config G H T N D)
open Concrete.Triad Concrete.ThreeNotice Concrete.ThreeMarked
open Concrete.PsReply

def fresh (h : G) (x : Fr) (t : Core) : Body G :=
  let a := t.1.val • h
  ⟨(a,t.2.1 • a),x,t.2.2⟩

def replaceCore (m : Vector6) (ρ : Opening) (e : Fr) (u : Frˣ) (x : Fr) (t : Core) : Core :=
  (t.1*u,e+t.2.1,t.2.2+x • (m,t.2.1,ρ))

theorem coreInjective (m : Vector6) (ρ : Opening) (e : Fr) (u : Frˣ) (x : Fr) :
    Function.Injective (replaceCore m ρ e u x) := by
  rintro ⟨i,z,t⟩ ⟨j,y,s⟩ h
  obtain ⟨hi,hz,ht⟩ := (show i*u = j*u ∧ e+z = e+y ∧
    t+x • (m,z,ρ) = s+x • (m,y,ρ) by simpa only [replaceCore,Prod.mk.injEq] using h)
  have := add_left_cancel hz
  subst y
  rw [mul_right_cancel hi,add_right_cancel ht]

theorem sameCore (h : G) (m : Vector6) (sig : G × G) (ρ : Opening)
    (e : Fr) (u : Frˣ) (x : Fr) (t : Core) (hu : u.val • h = sig.1)
    (auth : sig.2 = e • sig.1) :
    fresh h x (replaceCore m ρ e u x t) = body m sig ρ t x := by
  simp only [fresh,body,replaceCore,PS.blind,Units.val_mul,mul_smul,hu,auth,
    add_smul,smul_add]
  rw [smul_comm e t.1.val,smul_comm t.2.1 t.1.val]

def pack (p : Draft H N D G) : Ticket (Key H) N D G (Body G) :=
  ⟨p,FamilyTape.late s.toSetup p.header.commitments p.family,True⟩

def build (pk : Key H) (d : Fr) (nym : G) (n : N) (w : Words) (v : Coins) :=
  let C := FamilyTape.front s.h v.1
  pack s ⟨makeFront s.hash pk n d C,fresh s.h (decode (w 0)) v.2.1,
    FamilyTape.build s.h C nym (decode (w 1)) (decode (w 2)) v.2.2⟩

def shift (m : Vector6) (e d : Fr) (u : Frˣ) (w : Words) (v : Coins) : Coins :=
  (FamilyTape.blind m d v.1, replaceCore m v.1 e u (decode (w 0)) v.2.1,
    FamilyTape.shift m v.1 d (decode (w 1)) (decode (w 2)) v.2.2)

theorem oneToOne (m : Vector6) (e d : Fr) (u : Frˣ) (w : Words) :
    Function.Injective (shift m e d u w) := by
  rintro ⟨ρ,i,b⟩ ⟨σ,j,t⟩ h
  simp only [shift,FamilyTape.blind,Prod.mk.injEq] at h
  obtain ⟨ho,hi,hb⟩ := h
  have := add_right_cancel ho
  subst σ
  rw [coreInjective _ _ _ _ _ hi,FamilyTape.injective _ _ _ _ _ hb]

variable (pk : Key H) (m : Vector6) (sig : G × G) (n : N) (w : Words)
theorem packet (v : Coins) (u : Frˣ) (e d : Fr)
    (hu : u.val • s.h = sig.1) (auth : sig.2 = e • sig.1)
    (rel : d • s.h = s.g) (date : (m 1).val ≤ 40176) :
    build s pk (m 0) (Pseudonym.nym s.z s.scope m) n w (shift m e d u w v) =
      ticket (plan s pk m sig n v) w := by
  dsimp only [build,shift]
  rw [sameCore _ _ _ _ _ _ _ _ hu auth,FamilyTape.aligned s.toSetup m _ d rel,
    FamilyTape.packet s.toSetup m _ d _ _ _ rel date]
  refine congrArg (fun r => Ticket.mk (play s pk m sig n v (decode ∘ w)) r True) ?_
  exact propext (FamilyTape.gate s.toSetup m v.1 (decode (w 1)) (decode (w 2)) v.2.2)

theorem law (e : Fr) (nz : sig.1 ≠ 0) (auth : sig.2 = e • sig.1)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) (date : (m 1).val ≤ 40176) :
    (fun v => ticket (plan s pk m sig n v) w) <$> draw Coins =ᵈ
      build s pk (m 0) (Pseudonym.nym s.z s.scope m) n w <$> draw Coins := by
  obtain ⟨d,hd⟩ := cyc s.g
  obtain ⟨u,hu⟩ := Representation.coordinate _ _ cyc nz
  have h := (Uniform.permute _ (oneToOne m e d u w)).map
    (build s pk (m 0) (Pseudonym.nym s.z s.scope m) n w)
  rw [← comp_map] at h
  have eq := funext (fun z => packet s pk m sig n w z u e d hu auth hd date)
  exact (show (build s pk (m 0) (Pseudonym.nym s.z s.scope m) n w ∘
    shift m e d u w) = _ from eq) ▸ h
end

end CredProofs.Security.Concrete.PsTape

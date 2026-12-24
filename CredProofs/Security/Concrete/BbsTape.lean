import CredProofs.Security.Concrete.BbsReply
import CredProofs.Security.Concrete.FamilyTape
import CredProofs.Security.Concrete.Representation

/-! App. E. Public BBS reconstruction with a linked sample. The translation by witness-dependent coordinates is used only to compare distributions. -/
namespace CredProofs.Security.Concrete.BbsTape
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.BbsPort
variable (s : Config G H T N D)
open Concrete.Triad Concrete.ThreeNotice Concrete.ThreeMarked
open Concrete.BbsReply

def pack (p : Draft H N D G) : Ticket H N D G (Body G) :=
  ⟨p,∀ j, p.header.commitments j ≠ 0,
    p.body.c ≠ 0 ∧ nonzero p.body.z ∧ FamilyTape.late s.toSetup p.header.commitments p.family⟩

def build (pk : H) (pair : G × G) (d : Fr) (nym : G) (n : N) (w : Words) (v : Coins) :=
  let (ρ,⟨i,j⟩,mask,coins) := v
  let C := FamilyTape.front s.h ρ
  pack s ⟨makeFront s.hash pk n d C,
    ⟨i.val • pair.1,i.val • pair.2,j.val • s.h,decode (w 0),mask⟩,
    FamilyTape.build s.h C nym (decode (w 1)) (decode (w 2)) coins⟩

def shift (m : Vector6) (e d : Fr) (u l : Frˣ) (w : Words) (v : Coins) : Coins :=
  let (ρ,⟨i,j⟩,mask,coins) := v
  (FamilyTape.blind m d ρ, (i*(j*u),j*l),
    BBS.respond mask e i j (fun k => m k.succ) ρ (decode (w 0)),
    FamilyTape.shift m ρ d (decode (w 1)) (decode (w 2)) coins)

theorem oneToOne (m : Vector6) (e d : Fr) (u l : Frˣ) (w : Words) :
    Function.Injective (shift m e d u l w) := by
  rintro ⟨ρ,⟨i,j⟩,a,b⟩ ⟨σ,⟨i',j'⟩,a',b'⟩ h
  simp only [shift,FamilyTape.blind,BBS.respond,Prod.mk.injEq] at h
  obtain ⟨ho,⟨hi,hj⟩,ha,hb⟩ := h
  have := add_right_cancel ho
  subst σ
  have := mul_right_cancel hj
  subst j'
  have := mul_right_cancel hi
  subst i'
  rw [add_right_cancel ha,FamilyTape.injective _ _ _ _ _ hb]

theorem packed (pk : H) (m : Vector6) (sig : G × Fr) (n : N) (v : Coins) (w : Words) :
    pack s (play s pk m sig n v (decode ∘ w)) = ticket (plan s pk m sig n v) w := by
  unfold pack ticket
  let f := play s pk m sig n v (decode ∘ w)
  refine congrArg (fun r => Ticket.mk f (∀ j, f.header.commitments j ≠ 0)
    (f.body.c ≠ 0 ∧ nonzero f.body.z ∧ r)) ?_
  exact propext (FamilyTape.gate s.toSetup m v.1 (decode (w 1)) (decode (w 2)) v.2.2.2)

variable (k : Frˣ) (pair : G × G) (m : Vector6) (sig : G × Fr)
    (n : N) (w : Words)
local notation "pk" => k.val • s.bp

theorem packet (v : Coins) (u l : Frˣ) (d : Fr)
    (link : Visible.linked k.val pair) (hu : u.val • pair.1 = sig.1)
    (hl : l.val • s.h = num s (pk) m)
    (nz : num s (pk) m ≠ 0) (auth : (k.val + sig.2) • sig.1 = num s (pk) m)
    (rel : d • s.h = s.g) (date : (m 1).val ≤ 40176) :
    build s (pk) pair (m 0) (Pseudonym.nym s.z s.scope m) n w (shift m sig.2 d u l w v) =
      ticket (plan s (pk) m sig n v) w := by
  let i := v.2.1.1
  let j := v.2.1.2
  have left : (i*(j*u)).val • pair.1 = (i.val*j.val) • sig.1 := by
    rw [Units.val_mul,Units.val_mul,← mul_assoc,mul_smul,hu]
  have right : (i*(j*u)).val • pair.2 = (Randomization.points (num s (pk) m) sig i j).2.1 := by
    rw [link.2,smul_comm,left]
    exact (Security.Honest.Points.correct k _ sig i j nz auth).2.2.2.2.symm
  have last : (j*l).val • s.h = j.val • num s (pk) m := by rw [Units.val_mul,mul_smul,hl]
  rw [← packed]
  dsimp only [build,shift]
  rw [show (v.2.1.1 * (v.2.1.2 * u)).val • pair.2 = _ from right,
    show (v.2.1.1 * (v.2.1.2 * u)).val • pair.1 = _ from left,
    show (v.2.1.2 * l).val • s.h = _ from last,
    FamilyTape.aligned s.toSetup m _ d rel,
    FamilyTape.packet s.toSetup m _ d _ _ _ rel date]
  rfl

theorem law (link : Visible.linked k.val pair)
    (nz : num s (pk) m ≠ 0) (auth : (k.val + sig.2) • sig.1 = num s (pk) m)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) (date : (m 1).val ≤ 40176) :
    (fun v => ticket (plan s (pk) m sig n v) w) <$> draw Coins =ᵈ
      build s (pk) pair (m 0) (Pseudonym.nym s.z s.scope m) n w <$> draw Coins := by
  have ne : sig.1 ≠ 0 := by intro e; exact nz (by rw [← auth,e,smul_zero])
  obtain ⟨d,hd⟩ := cyc s.g
  obtain ⟨r,hr⟩ := Representation.coordinate _ _ cyc link.1
  obtain ⟨b,hb⟩ := Representation.coordinate _ _ cyc ne
  obtain ⟨l,hl⟩ := Representation.coordinate _ _ cyc nz
  have hu : (b/r).val • pair.1 = sig.1 := by
    rw [← hr,← mul_smul,← Units.val_mul,div_mul_cancel,hb]
  have h := (Uniform.permute _ (oneToOne m sig.2 d (b/r) l w)).map
    (build s (pk) pair (m 0) (Pseudonym.nym s.z s.scope m) n w)
  rw [← comp_map] at h
  have eq := funext (fun z => packet s k pair m sig n w z (b/r) l d link hu hl nz auth hd date)
  exact (show (build s (pk) pair (m 0) (Pseudonym.nym s.z s.scope m) n w ∘
    shift m sig.2 d (b/r) l w) = _ from eq) ▸ h
end

end CredProofs.Security.Concrete.BbsTape

import CredProofs.Security.Concrete.FamilyTape
import CredProofs.Security.Concrete.SharpReply

/-! App. D.E. The scalar coordinates of the signature and the numerator justify a permutation. Only the issuer point, disclosure, pseudonym and request are used to produce the public transcript. -/
namespace CredProofs.Security.Concrete.SharpTape
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)

def body (issuer : G) (a b : Frˣ) (z : Fr) : Body G :=
  ⟨a.val • s.U,a.val • issuer,b.val • s.U,z • s.H⟩

def build (issuer : G) (disclosed : Fr) (nym : G) (n : N)
    (w : Fin 4 → Fr) (t : SharpReply.Tape) : Packet G N D :=
  let (⟨a,b⟩,z,r,u,v,coins) := t
  let C := FamilyTape.front s.h r
  ⟨makeFront s.hash issuer n disclosed C,body s issuer a b z,(w 0,u),(w 1,v),
    FamilyTape.build s.h C nym (w 2) (w 3) coins⟩

def good (p : Packet G N D) : Prop :=
  p.body.blinded ≠ 0 ∧ ∀ j, p.header.commitments j ≠ 0

def keep (p : Packet G N D) : Prop :=
  FamilyTape.late s.toSetup p.header.commitments p.family

def change (m : Vector6) (secret e d : Fr) (u v : Frˣ)
    (w : Fin 4 → Fr) (t : SharpReply.Tape) : SharpReply.Tape :=
  let (⟨i,j⟩,z,ρ,y,r,coins) := t
  ((i*(j*u),j*v),secret+z,FamilyTape.blind m d ρ,y + w 0 • (secret+z),
    r + w 1 • (e,i.val,j.val⁻¹,z,m,ρ),FamilyTape.shift m ρ d (w 2) (w 3) coins)

theorem injective (m : Vector6) (secret e d : Fr) (u v : Frˣ) (w : Fin 4 → Fr) :
    Function.Injective (change m secret e d u v w) := by
  rintro ⟨⟨i,j⟩,z,ρ,a,b,t⟩ ⟨⟨l,r⟩,x,σ,c,f,y⟩ h
  simp only [change,Prod.mk.injEq,FamilyTape.blind] at h
  obtain ⟨⟨hi,hj⟩,hz,hρ,ha,hb,ht⟩ := h
  have := mul_right_cancel hj
  subst r
  have := mul_right_cancel hi
  subst l
  have := add_left_cancel hz
  subst x
  have := add_right_cancel hρ
  subst σ
  rw [add_right_cancel ha,add_right_cancel hb,FamilyTape.injective _ _ _ _ _ ht]

theorem points (k u v i j : Frˣ) (secret z e : Fr) (tag num : G)
    (hu : u.val • s.U = tag) (hv : v.val • s.U = num)
    (auth : (k.val + e) • tag = num) (nz : num ≠ 0) :
    let (a,b,t) := BBS.points num (tag,e) i j
    body s (k.val • s.U) (i*(j*u)) (j*v) (secret+z) =
      ⟨a,b,t,(secret+z) • s.H⟩ := by
  have eq := (Security.Honest.Points.correct k num (tag,e) i j nz auth).2.2.2.2
  have left : (i*(j*u)).val • s.U = (i.val*j.val) • tag := by
    rw [Units.val_mul,Units.val_mul,← mul_assoc,mul_smul,hu]
  have right : (i*(j*u)).val • k.val • s.U = (BBS.points num (tag,e) i j).2.1 := by
    rw [smul_comm,left]
    exact eq.symm
  have last : (j*v).val • s.U = j.val • num := by rw [Units.val_mul,mul_smul,hv]
  dsimp only [body]
  rw [right,left,last]
  rfl
theorem packet (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
    (w : Fin 4 → Fr) (t : SharpReply.Tape) (k u v : Frˣ) (d : Fr)
    (hu : u.val • s.U = sig.1)
    (hv : v.val • s.U = Keyed.numerator s.B s.Y (secret • s.H) m)
    (auth : (k.val + sig.2) • sig.1 = Keyed.numerator s.B s.Y (secret • s.H) m)
    (nz : Keyed.numerator s.B s.Y (secret • s.H) m ≠ 0)
    (rel : d • s.h = s.g) (ok : (m 1).val ≤ 40176) :
    build s (k.val • s.U) (m 0) (Pseudonym.nym s.z s.scope m) n w
        (change m secret sig.2 d u v w t) =
      SharpReply.play s (k.val • s.U) m secret sig n t w := by
  dsimp only [build,change]
  rw [points s k u v t.1.1 t.1.2 secret t.2.1 sig.2 _ _ hu hv auth nz,
    FamilyTape.aligned s.toSetup _ _ d rel,
    FamilyTape.packet s.toSetup m t.2.2.1 d _ _ _ rel ok]
  rfl

theorem coordinate (base x : G) (cyclic : ∀ y : G, ∃ d : Fr, d • base = y)
    (nz : x ≠ 0) : ∃ t : Frˣ, t.val • base = x := by
  obtain ⟨d,rfl⟩ := cyclic x
  have ne : d ≠ 0 := by rintro rfl; exact nz (zero_smul _ _)
  exact ⟨Units.mk0 d ne,rfl⟩

theorem public_law (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
    (w : Fin 4 → Fr) (k : Frˣ) (gen : ∀ y : G, ∃ d : Fr, d • s.U = y)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (auth : (k.val + sig.2) • sig.1 = Keyed.numerator s.B s.Y (secret • s.H) m)
    (nz : Keyed.numerator s.B s.Y (secret • s.H) m ≠ 0)
    (ok : (m 1).val ≤ 40176) :
    (fun t => SharpReply.play s (k.val • s.U) m secret sig n t w) <$> draw SharpReply.Tape =ᵈ
      build s (k.val • s.U) (m 0) (Pseudonym.nym s.z s.scope m) n w <$> draw SharpReply.Tape := by
  have tag : sig.1 ≠ 0 := by
    intro z
    exact nz (by rw [← auth,z,smul_zero])
  obtain ⟨d,hd⟩ := cyc s.g
  obtain ⟨u,hu⟩ := coordinate _ _ gen tag
  obtain ⟨v,hv⟩ := coordinate _ _ gen nz
  have h := (Uniform.permute _ (injective m secret sig.2 d u v w)).map
    (build s (k.val • s.U) (m 0) (Pseudonym.nym s.z s.scope m) n w)
  rw [← comp_map] at h
  have eq := funext (fun t => packet s m secret sig n w t k u v d hu hv auth nz hd ok)
  exact (show (build s (k.val • s.U) (m 0) (Pseudonym.nym s.z s.scope m) n w ∘
    change m secret sig.2 d u v w) = _ from eq) ▸ h
end

end CredProofs.Security.Concrete.SharpTape

import CredProofs.Security.Concrete.PublicSlots
import CredProofs.Security.Concrete.IssuerKeys
import CredProofs.Security.Honest.Pairing

/-! §VII.A–B. PS public key and verifier for a six-coordinate input. Two compatible replies give a candidate of the same type scored by the signing service. -/
namespace CredProofs.Security.Concrete.PsPort
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]

structure Config (G H T N D : Type) [AddCommGroup G] [Module Fr G] [AddCommGroup H]
    [Module Fr H] [AddCommGroup T] [Module Fr T] extends Setup G where
  e : G →ₗ[Fr] H →ₗ[Fr] T
  bp : H
  signBase : G
  hash : (H × (Fin 6 → H)) → N → Fr → (Fin 2 → G) → D

variable (s : Config G H T N D)
abbrev Key (H : Type) := H × (Fin 6 → H)
abbrev Response := PS.Response Fr 2
abbrev Image (T G : Type) := T × Fr × (Fin 2 → G)
abbrev First (T G : Type) := (G × G) × Image T G
structure Body (G : Type) where
  points : G × G
  c : Fr
  z : Response

def pairing (a : G) (b : H) := s.e a b
theorem bilinear_pair : bilinear (F:=Fr) (pairing s) := by
  refine ⟨fun _ _ _ => map_add _ _ _,fun a b x => ?_⟩
  simp [pairing,map_smul]

abbrev Frame (H N D G : Type) := Header (Key H) N D G
def first (f : Frame H N D G) (v : Body G) : First T G :=
  (v.points,PS.reconstruct (pairing s) s.bp f.context s.g s.h v.points.1 v.points.2
    overlap.positions f.disclosed f.commitments v.c v.z)

def unpack (u : G × G) (r : Response) : Triad.Recovered (G × G) Empty :=
  .inl (r.1,(u.1,u.2 - r.2.1 • u.1),r.2.2)

def inputs : Triad.Inputs (Key H) N D G (Body G) (First T G) (G × G) Empty where
  toSetup := s.toSetup
  hash := s.hash
  first := first s
  verify _ p w := PS.accepts decode p.points.1 p.c w
  authentic := Relations.psCheck (pairing s) s.bp
  exception _ := Empty.elim
  recover _ p q := unpack p.points (Readers.diff (p.c,p.z) (q.c,q.z))

def reg := ps s.signBase s.bp (pairing s)

def key (k : PSKeys) := Relations.psKey s.bp (IssuerKeys.plain k)

def exponent (k : PSKeys) (m : Vector6) := k.1.val + ∑ j, m j * (k.2 j).val

theorem issued (k : PSKeys) (m : Vector6) (sig : G × G) (hb : s.signBase ≠ 0)
    (out : possible ((reg s).sign k m) (some sig)) :
    Relations.psCheck (pairing s) s.bp (key s k) m sig ∧ sig.2 = exponent k m • sig.1 := by
  change possible (some <$> PS.issue (draw Frˣ) s.signBase (IssuerKeys.plain k) m) (some sig) at out
  rw [possible,support_map] at out
  obtain ⟨a,hs,h⟩ := out
  cases Option.some.inj h
  simp only [PS.issue,mem_support_bind_iff,mem_support_pure_iff] at hs
  obtain ⟨u,_,rfl⟩ := hs
  exact ⟨Security.Honest.Pairing.signed _ _ _ _ _ s.signBase hb (bilinear_pair s),rfl⟩

end

end CredProofs.Security.Concrete.PsPort

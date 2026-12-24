import CredProofs.Security.Concrete.PublicSlots
import CredProofs.Security.Honest.BBSPoints

/-! App. C.A and §VII.B. Registered BBS three-role frame, including all response filters and both exceptional issuer outputs. -/
namespace CredProofs.Security.Concrete.BbsPort
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]

structure Config (G H T N D : Type) [AddCommGroup G] [Module Fr G] [AddCommGroup H]
    [Module Fr H] [AddCommGroup T] [Module Fr T] extends Setup G where
  e : G →ₗ[Fr] H →ₗ[Fr] T
  bp : H
  P : G
  Q : G
  Y : Fin 6 → G
  domain : H → Fr
  hash : H → N → Fr → (Fin 2 → G) → D

variable (s : Config G H T N D)

abbrev Response := BBS.Response Fr 2
abbrev Exception := Fr ⊕ Vector6
abbrev Image (G : Type) := G × G × (Fin 2 → G)
abbrev First (G : Type) := G × G × G × Image G
structure Body (G : Type) where
  a : G
  b : G
  d : G
  c : Fr
  z : Response

def pos : Fin 2 → Fin 5 := ![0,1]
theorem coords (i : Fin 2) : (pos i).succ = overlap.positions i := by
  fin_cases i <;> rfl

def pairing (a : G) (b : H) := s.e a b
theorem bilinear_pair : bilinear (F:=Fr) (pairing s) := by
  refine ⟨fun _ _ _ => map_add _ _ _,fun a b x => ?_⟩
  simp [pairing,map_smul]

def num (k : H) := Relations.messageBase s.P s.Q s.Y (s.domain k)
def known (f : Header H N D G) := s.P + s.domain f.context • s.Q + f.disclosed • s.Y 0

def first (f : Header H N D G) (v : Body G) : First G :=
  (v.a,v.b,v.d,BBS.reconstruct s.g s.h (known s f) (fun i => s.Y i.succ)
    pos f.commitments v.a v.b v.d v.c v.z)

def verify (f : Header H N D G) (v : Body G) (w : Word) : Prop :=
  BBS.checks decode w (pairing s) f.context s.bp v.a v.b v.d f.commitments v.c v.z

def exceptional (k : H) : Exception → Prop
  | .inl y => ∃ a : G, a ≠ 0 ∧ s.e a (k+y • s.bp) = 0
  | .inr m => BBS.generatorRelation (num s k) m

def whole (x : Fr) (m : Fin 5 → Fr) : Vector6 := Fin.cons x m
def unpack (x : Fr) (a : G) (r : Response) : Triad.Recovered (G × Fr) Exception :=
  let m := whole x r.2.2.2.1
  if r.2.1 = 0 then .inr (.inl r.1)
  else if r.2.2.1 = 0 then .inr (.inr m)
  else .inl (m,((r.2.2.1 / r.2.1) • a,r.1),r.2.2.2.2)

def inputs : Triad.Inputs H N D G (Body G) (First G) (G × Fr) Exception where
  toSetup := s.toSetup
  hash := s.hash
  first := first s
  verify := verify s
  authentic k := Relations.bbsCheck (pairing s) s.bp k (num s k)
  exception := exceptional s
  recover f p q := unpack f.disclosed p.a (Readers.diff (p.c,p.z) (q.c,q.z))

end

end CredProofs.Security.Concrete.BbsPort

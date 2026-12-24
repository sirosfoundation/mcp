import CredProofs.Security.Concrete.PsRead
import CredProofs.Security.Concrete.DisjointSlice

/-! §VII.A. PS first messages at full width, with a single authenticated vector and the native family reader. -/
namespace CredProofs.Security.Concrete.DisjointPs
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.DisjointFamily Concrete.DisjointJoin Schemes.Readers

open Concrete.DisjointSlice
variable {H T : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]

variable (s : PsPort.Config G H T N D) (f : Frame (PsPort.Key H) N D G)
abbrev Response := PS.Response Fr 3
def short (u : Response) : PsPort.Response := (u.1,u.2.1,u.2.2 ∘ Fin.castSucc)
def first (a b : G) (z : Fr × Response) :=
  PS.reconstruct (PsPort.pairing s) s.bp f.context s.g s.h a b disjoint.positions
    f.disclosed f.commitments z.1 z.2
def crop (u : T × Fr × (Fin 3 → G)) : PsPort.Image T G :=
  (u.1,u.2.1,u.2.2 ∘ Fin.castSucc)

theorem slice (a b : G) (z : Fr × Response) :
    crop (first s f a b z) = PsRead.relation s f.context a (short z.2) -
      z.1 • PsRead.target s (restrict f) (a,b) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  simp only [first,crop,PS.reconstruct,PS.image,Prod.snd_sub,Prod.smul_snd,
    Pi.sub_apply,Pi.smul_apply,Function.comp_apply,Relations.commitments,coords]
  rfl

theorem recover (p : Proof G) (q : Pairs s.toSetup f p) (a b : G)
    (u v : Fr × Response) (h : a ≠ 0) (ne : u.1 ≠ v.1)
    (same : first s f a b u = first s f a b v) :
    let r := diff u v
    Relations.psCheck (PsPort.pairing s) s.bp f.context r.1 (a,b-r.2.1 • a) ∧
    signed s.toSetup f p q r.1 r.2.2 := by
  have trim := congrArg crop same
  rw [slice,slice] at trim
  have auth := PsRead.represents s (restrict f) (a,b) _ h
    (Representation.linear _ _ (u.1,short u.2) (v.1,short v.2) trim ne)
  have link := coordinates s.toSetup f.commitments u.1 v.1
    (fun i => (u.2.1 (disjoint.positions i),u.2.2.2 i))
    (fun i => (v.2.1 (disjoint.positions i),v.2.2.2 i))
    ne (fun i => congrArg (fun x => x.2.2 i) same)
  refine ⟨auth.1,signed_of _ _ _ _ _ _ auth.2.1 link⟩
end

end CredProofs.Security.Concrete.DisjointPs

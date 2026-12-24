import CredProofs.Security.Concrete.BbsRead
import CredProofs.Security.Concrete.DisjointSlice

/-! §VII.A. Retain the BBS authentication and both tested alternatives at the three committed positions. -/
namespace CredProofs.Security.Concrete.DisjointBbs
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.DisjointFamily Concrete.DisjointJoin Schemes.Readers

open Concrete.DisjointSlice
variable {H T : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]

variable (s : BbsPort.Config G H T N D) (f : Frame H N D G)
abbrev Response := BBS.Response Fr 3
def short (u : Response) : BbsPort.Response :=
  (u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2 ∘ Fin.castSucc)
def pos : Fin 3 → Fin 5 := ![0,1,2]
theorem index (i : Fin 3) : (pos i).succ = disjoint.positions i := by
  fin_cases i <;> rfl
theorem trimPos (i : Fin 2) : pos i.castSucc = BbsPort.pos i := by
  fin_cases i <;> rfl
def first (a b d : G) (z : Fr × Response) :=
  BBS.reconstruct s.g s.h (BbsPort.known s (restrict f)) (fun j => s.Y j.succ)
    pos f.commitments a b d z.1 z.2
def crop (a b d : G) (u : G × G × (Fin 3 → G)) : BbsPort.First G :=
  (a,b,d,u.1,u.2.1,u.2.2 ∘ Fin.castSucc)
def small (a b d : G) (z : Fr × Response) : BbsPort.Body G :=
  ⟨a,b,d,z.1,short z.2⟩

theorem slice (a b d : G) (z : Fr × Response) :
    crop a b d (first s f a b d z) = BbsPort.first s (restrict f) (small a b d z) := by
  simp only [first,crop,BbsPort.first,small,BBS.reconstruct,restrict,short]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
  funext i
  simp only [Function.comp_apply,trimPos]

theorem recover (p : Proof G) (q : Pairs s.toSetup f p) (a b d : G)
    (u v : Fr × Response) (h : a ≠ 0)
    (pair : BbsPort.pairing s a f.context = BbsPort.pairing s b s.bp)
    (ne : u.1 ≠ v.1) (same : first s f a b d u = first s f a b d v) :
    let r := diff u v
    let m := Registration.prepend f.disclosed r.2.2.2.1
    if r.2.1 = 0 then BbsPort.exceptional s f.context (.inl r.1)
    else if r.2.2.1 = 0 then BbsPort.exceptional s f.context (.inr m)
    else Relations.bbsCheck (BbsPort.pairing s) s.bp f.context (BbsPort.num s f.context)
      m ((r.2.2.1/r.2.1) • a,r.1) ∧ signed s.toSetup f p q m r.2.2.2.2 := by
  have trim := congrArg (crop a b d) same
  rw [slice,slice] at trim
  have auth := BbsRead.check s (restrict f) (small a b d u) _ h pair
    (BbsLinear.decoded s (restrict f) _ _ trim ne)
  have link := coordinates s.toSetup f.commitments u.1 v.1
    (fun i => (u.2.2.2.2.1 (pos i),u.2.2.2.2.2 i))
    (fun i => (v.2.2.2.2.1 (pos i),v.2.2.2.2.2 i))
    ne (fun i => congrArg (fun x => x.2.2 i) same)
  change PublicScore.linked (BbsPort.inputs s) (restrict f)
    (BbsPort.unpack f.disclosed a (short (diff u v))) at auth
  unfold BbsPort.unpack at auth
  dsimp only
  split at auth
  next hz => simp only [short] at hz; rw [ite_eq_left hz]; exact auth
  next hn =>
    simp only [short] at hn
    rw [ite_eq_right hn]
    split at auth
    next hz => simp only [short] at hz; rw [ite_eq_left hz]; exact auth
    next hn' =>
      simp only [short] at hn'
      rw [ite_eq_right hn']
      refine ⟨auth.1,signed_of _ _ _ _ _ _ auth.2.1 ?_⟩
      intro i
      rw [← index]
      exact link i
end

end CredProofs.Security.Concrete.DisjointBbs

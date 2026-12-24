import CredProofs.Security.Concrete.SharpCore
import CredProofs.Security.Concrete.DisjointSlice

/-! §VII.A. Distinct holder and validity pairs on the same blinded point. The reader keeps all three openings and both issuer alternatives. -/
namespace CredProofs.Security.Concrete.DisjointSharp
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.DisjointFamily Concrete.DisjointJoin Schemes.Readers

open Concrete.DisjointSlice

variable (s : SharpFrame.Config G N D) (f : Frame G N D G)
abbrev Response := Keyed.Response Fr 3
def short (u : Response) : Keyed.Response Fr 2 :=
  (u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,u.2.2.2.2.2 ∘ Fin.castSucc)
def first (b : SharpFrame.Body G) (z : Fr × Response) :=
  Keyed.reconstruct s.B s.H s.g s.h s.Y disjoint.positions
    b.a b.b b.d b.blinded f.disclosed f.commitments z.1 z.2
def crop (u : G × G × Fr × (Fin 3 → G)) : SharpLinear.Image G :=
  (u.1,u.2.1,u.2.2.1,u.2.2.2 ∘ Fin.castSucc)

theorem slice (b : SharpFrame.Body G) (z : Fr × Response) :
    crop (first s f b z) = SharpLinear.representation s b (short z.2) -
      z.1 • SharpLinear.target s (restrict f) b := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
  simp only [first,crop,Keyed.reconstruct,Prod.snd_sub,Prod.smul_snd,
    Pi.sub_apply,Pi.smul_apply,Function.comp_apply,Relations.commitments,coords]
  rfl

def resolvedAt (x : Fr) (p : Proof G) (q : Pairs s.toSetup f p) : Readout Fr G 6 3 → Prop
  | .inl (tag,e,h,m,ρ) => tag ≠ 0 ∧ x+e ≠ 0 ∧
    (x+e) • tag = Keyed.numerator s.B s.Y (h • s.H) m ∧ signed s.toSetup f p q m ρ
  | .inr (.inl y) => y • s.U = x • s.U
  | .inr (.inr (h,m)) => Keyed.numerator s.B s.Y (h • s.H) m = 0

theorem recover (p : Proof G) (q : Pairs s.toSetup f p) (b : SharpFrame.Body G)
    (x : Fr) (i j : Fr × Fr) (u v : Fr × Response) (a : b.a ≠ 0) (d : b.d ≠ 0)
    (key : b.b = x • b.a) (ni : i.1 ≠ j.1) (ne : u.1 ≠ v.1)
    (hold : Keyed.holderFirst s.H b.blinded i.1 i.2 = Keyed.holderFirst s.H b.blinded j.1 j.2)
    (same : first s f b u = first s f b v) :
    resolvedAt s f x p q (readCore b.a i j u v) := by
  have trim := congrArg crop same
  rw [slice,slice] at trim
  have owner := Representation.linear (LinearMap.toSpanSingleton Fr G s.H) b.blinded i j hold ni
  have row := Representation.linear _ _ (u.1,short u.2) (v.1,short v.2) trim ne
  obtain ⟨eq,hg,disc,_⟩ := SharpCore.factors s x
    ⟨restrict f,b,i,(u.1,short u.2),p⟩ (diff i j) (short (diff u v)) key owner row
  have link := coordinates s.toSetup f.commitments u.1 v.1
    (fun k => (u.2.2.2.2.2.1 (disjoint.positions k),u.2.2.2.2.2.2 k))
    (fun k => (v.2.2.2.2.2.1 (disjoint.positions k),v.2.2.2.2.2.2 k))
    ne (fun k => congrArg (fun y => y.2.2.2 k) same)
  have joined := signed_of s.toSetup f p q (diff u v).2.2.2.2.1 (diff u v).2.2.2.2.2 disc link
  dsimp only [short] at eq hg
  unfold readCore
  generalize diff u v = r at *
  let h := diff i j - r.2.2.2.1
  change resolvedAt s f x p q (if r.2.1 = 0 then .inr (.inl (-r.1))
    else if r.2.2.1 = 0 then .inr (.inr (h,r.2.2.2.2.1))
    else .inl ((r.2.2.1/r.2.1) • b.a,r.1,h,r.2.2.2.2.1,r.2.2.2.2.2))
  split
  next hz =>
    rw [hz,zero_smul] at eq
    have e := (smul_eq_zero.mp eq).resolve_right a
    exact congrArg (fun y : Fr => y • s.U) (eq_neg_of_add_eq_zero_left e).symm
  next n =>
    split
    next hz =>
      rw [hz,zero_smul] at hg
      exact hg
    next nz =>
      refine ⟨smul_ne_zero (div_ne_zero nz n) a,?_,?_,joined⟩
      · intro bad
        rw [bad,zero_smul] at eq
        exact smul_ne_zero n d eq.symm
      · rw [smul_comm,eq,← mul_smul,div_mul_cancel₀ _ n]
        exact hg.symm
end

end CredProofs.Security.Concrete.DisjointSharp

import CredProofs.Theory.Growing.Joint

/-! A common implementation of both projections. One bit string splits
into an independent draw of the sibling parameters and a second block
for the original prover or for the approximation to the exposed wallet. -/
namespace CredProofs.Theory.Growing
open Model Model.Installation Primitives OracleComp ENNReal
open Lemmas.Probability.Distance
noncomputable section

def divide (k n : Nat) : Bits (k+n) ≃ Bits k × Bits n :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem independent (k n : Nat) :
    divide k n <$> uniform (Bits (k+n)) =ᵈ
      (do return (← uniform (Bits k),← uniform (Bits n))) := by
  let : SampleableType (Bits k) := SampleableType.ofFintype _
  let : SampleableType (Bits n) := SampleableType.ofFintype _
  let : SampleableType (Bits (k+n)) := SampleableType.ofFintype _
  let : SampleableType (Bits k × Bits n) := SampleableType.ofFintype _
  refine (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (divide k n).bijective).trans ?_
  exact (SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (f:=@Prod.mk (Bits k) (Bits n)) Function.bijective_id).symm

variable {A T U : Type}

def combine (h : Seed A) (v : Seed T) (join : A → T → U) : Seed U :=
  ⟨h.length+v.length, fun x =>
    let z := divide h.length v.length x
    join (h.produce z.1) (v.produce z.2)⟩

theorem fee (p : Law A) (h : Seed A) (v : Seed T) (join : A → T → U) :
    distance (do let s ← p; return join s (← v.law)) (combine h v join).law
      ≤ distance p h.law := by
  let k := fun s => do return join s (← v.law)
  have he : (combine h v join).law =ᵈ h.law >>= k := by
    have H := (independent h.length v.length).map
      (fun z => join (h.produce z.1) (v.produce z.2))
    simp only [← comp_map,map_bind,map_pure] at H
    simpa only [k,Seed.law,combine,bind_map_left,Function.comp_def,map_eq_bind_pure_comp,
      bind_assoc,pure_bind] using! H
  exact (distance_congr (p:=p >>= k) EvalDistEq.rfl he).trans_le
    (distance_bind_le_of_common_kernel p h.law k)

namespace Profile
variable (d : Profile)
def Other : d.Index → Type :=
  Fin.cons (α := fun _ => Type) (d.c.Parameter × d.f.Parameters d.s.members)
    (fun i => (d.blocks.project i).Other × d.s.core.Parameter)

def rest : (i : d.Index) → Law (d.Other i) :=
  Fin.cons (α := fun i => Law (d.Other i))
    (do return (← d.c.setup,← d.f.setup d.s.members))
    (fun i => do return (← (d.blocks.project i).draw, ← d.s.core.setup))

def join (T : Type) : (i : d.Index) → d.Other i → T → d.tape T i :=
  Fin.cons (α := fun i => d.Other i → T → d.tape T i)
    (fun u t => (u.1,u.2,t)) (fun _ u t => (u.1,u.2,t))

abbrev Siblings := ∀ i, Seed (d.Other i)

def supply (h : d.Siblings) (v : Seed T) (i : d.Index) :=
  combine (h i) v (d.join T i)

def cost (h : d.Siblings) (i : d.Index) := distance (d.rest i) (h i).law

end Profile
variable {d : Profile}

theorem pointwise (x : Point d) (h : d.Siblings) (v : Seed x.T)
    (hv : x.approx = v.law) (i : d.Index) :
    x.payment (d.supply h v) i ≤ d.cost h i := by
  have eq : x.law i = (do let s ← d.rest i; return d.join x.T i s (← v.law)) := by
    induction i using Fin.cases with
    | zero =>
      change d.s.coreTape x.approx = do
        let p ← (do return (← d.c.setup,← d.f.setup d.s.members))
        return (p.1,p.2,← v.law)
      simp only [coreTape,hv,bind_assoc,pure_bind]
    | succ i =>
      change (d.blocks.project i).tape (d.s.familyTape x.approx) = do
        let p ← (do return (← (d.blocks.project i).draw, ← d.s.core.setup))
        return (p.1,p.2,← v.law)
      simp only [Selection.Projection.tape,familyTape,hv,bind_assoc,pure_bind]
  unfold Point.payment
  rw [eq]
  exact fee _ _ _ _

end
end CredProofs.Theory.Growing

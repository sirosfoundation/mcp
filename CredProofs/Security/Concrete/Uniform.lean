import CredProofs.Security.Concrete.Scalars

/-! §VII. Coordinate marginals and injective changes of variables on the actual finite tape law. -/
namespace CredProofs.Security.Concrete.Uniform
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem permute (f : X → X) (inj : Function.Injective f) :
    f <$> draw X =ᵈ draw X := by
  let : SampleableType X := SampleableType.ofFintype X
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective
    ⟨inj,Finite.surjective_of_injective inj⟩

theorem split (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    draw (X × Y) =ᵈ (do let a ← draw X; let b ← draw Y; pure (a,b)) := by
  let : SampleableType X := SampleableType.ofFintype X
  let : SampleableType Y := SampleableType.ofFintype Y
  let : SampleableType (X × Y) := SampleableType.ofFintype (X × Y)
  exact (SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (f:=@Prod.mk X Y) Function.bijective_id).symm

theorem swap (k : X → Y) (f : X × Y → X × Y) (inj : Function.Injective f)
    (read : ∀ a, (f a).2 = k a.1) :
    k <$> draw X =ᵈ draw Y := by
  have hh := (split X Y).map (fun a => k a.1)
  have he := ((permute f inj).map Prod.snd).trans ((split X Y).map Prod.snd)
  have eq : Prod.snd ∘ f = fun a => k a.1 := funext read
  rw [← comp_map,eq] at he
  have h := hh.symm.trans he
  simp only [map_bind,map_pure,bind_pure] at h
  rw [map_eq_bind_pure_comp]
  exact (EvalDistEq.bind_right _ fun _ => (EvalDistEq.bind_const _ _).symm).trans
    (h.trans (EvalDistEq.bind_const _ _))

end CredProofs.Security.Concrete.Uniform

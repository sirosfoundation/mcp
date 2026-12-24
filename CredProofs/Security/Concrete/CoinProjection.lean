import CredProofs.Security.Concrete.PublicPrior

/-! §VII. The opening at signed coordinate one is uniform before any refusal test. -/
namespace CredProofs.Security.Concrete.CoinProjection
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicServiceData Concrete.ThreeReads
variable (pk : K) (n : N) (t : Cache K N D G F)
local notation "o" => oracle K N D G F
open Concrete.ThreeNotice Concrete.ThreeFresh
open Concrete.ThreeMarked Concrete.PriorCharge Lemmas.Probability.Distance

variable {R : Type} [Fintype R] [Nonempty R]
def coin (v : Opening × R) := v.1 0
def exchange (p : (Opening × R) × Fr) : (Opening × R) × Fr :=
  let (⟨ρ,v⟩,x) := p
  ((Function.update ρ 0 x,v),ρ 0)

omit [Fintype R] [Nonempty R] in
theorem swap : Function.Involutive (exchange (R:=R)) := by
  rintro ⟨⟨ρ,v⟩,x⟩
  simp [exchange]

theorem uniform_coin : coin <$> draw (Opening × R) =ᵈ draw Fr :=
  Uniform.swap coin exchange swap.injective (fun _ => rfl)

omit [AddCommGroup G] [Module Fr G] in
theorem finite (ht : Oracle.consistent t) :
    Oracle.consistent (PublicPrior.relevant pk n t) := by
  apply Set.Finite.subset ht
  intro i hi
  change (PublicPrior.relevant pk n t i).isSome at hi
  unfold PublicPrior.relevant at hi
  split at hi
  · exact hi
  · contradiction

end

end CredProofs.Security.Concrete.CoinProjection

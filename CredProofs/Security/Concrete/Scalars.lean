import CredProofs.Lemmas.Primality
import CredProofs.Schemes.Attempts

/-! §VII.B–C. A kernel-checked scalar prime and a sampler for each finite key space. -/
namespace CredProofs.Security.Concrete.Scalars
open OracleComp ENNReal Schemes Primitives

open Mathlib.Tactic.Primality (prime_of_lucasCheck)

private theorem factorOne : Nat.Prime 52437899 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (43, 1), (609743, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem factorTwo : Nat.Prime 63690073 := by
  refine prime_of_lucasCheck (a := 7)
    (factorization := [(2, 3), (3, 1), (2653753, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem factorThree : Nat.Prime 254760293 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (63690073, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, factorTwo, List.forall_mem_nil _⟩

theorem prime : Nat.Prime scalarOrder := by
  unfold scalarOrder
  refine prime_of_lucasCheck (a := 7)
    (factorization := [(2, 32), (3, 1), (11, 1), (19, 1), (10177, 1), (125527, 1), (859267, 1),
      (906349, 2), (2508409, 1), (2529403, 1), (52437899, 1), (254760293, 2)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
    norm_num, by norm_num, by norm_num, by norm_num, factorOne, factorThree,
    List.forall_mem_nil _⟩

instance : Fact (Nat.Prime scalarOrder) := ⟨prime⟩
instance : NeZero scalarOrder := ⟨prime.ne_zero⟩

abbrev Fr := ZMod scalarOrder

theorem order : Fintype.card Fr = scalarOrder := ZMod.card scalarOrder

noncomputable def draw (X : Type) [Fintype X] [Nonempty X] : Law X :=
  letI := SampleableType.ofFintype X
  uniformSample X

theorem atoms (X : Type) [Fintype X] [Nonempty X] : uniform (draw X) := by
  let : SampleableType X := SampleableType.ofFintype X
  exact fun x => SampleableType.prEvent_uniformSample_eq_singleton x

theorem full {X : Type} [Fintype X] [Nonempty X] (x : X) :
    possible (draw X) x := by
  let : SampleableType X := SampleableType.ofFintype X
  exact mem_support_uniformSample X

theorem field_order : 3 < Fintype.card Fr := by
  rw [order]
  decide

end CredProofs.Security.Concrete.Scalars

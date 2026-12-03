-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PrimeOrders
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

namespace DeviceBinding.AcceptedTranscript

/-- The BLS12-381 coordinate-field modulus from A.5.1. The scalar field
    and subgroup have the separate order `blsOrder`. -/
def blsBasePrime : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

open Mathlib.Tactic.Primality (prime_of_lucasCheck)

private theorem prime_51376543 : Nat.Prime 51376543 := by
  refine prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (7, 1), (151, 1), (8101, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, List.forall_mem_nil
    _⟩

private theorem prime_52437899 : Nat.Prime 52437899 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (43, 1), (609743, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_475709467 : Nat.Prime 475709467 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (47, 1), (1686913, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_927093389 : Nat.Prime 927093389 := by
  refine prime_of_lucasCheck (a := 3)
    (factorization := [(2, 2), (13, 1), (409, 1), (43591, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_13090036741 : Nat.Prime 13090036741 := by
  refine prime_of_lucasCheck (a := 10)
    (factorization := [(2, 2), (3, 1), (5, 1), (11, 1), (47, 1), (421987, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    List.forall_mem_nil _⟩

private theorem prime_43670061551 : Nat.Prime 43670061551 := by
  refine prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (5, 2), (17, 1), (51376543, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_51376543, List.forall_mem_nil _⟩

private theorem prime_9272813673901 : Nat.Prime 9272813673901 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 1), (5, 2), (7, 1), (7577, 1), (582767, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    List.forall_mem_nil _⟩

private theorem prime_64881703735777 : Nat.Prime 64881703735777 := by
  refine prime_of_lucasCheck (a := 5)
    (factorization := [(2, 5), (3, 7), (927093389, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, prime_927093389, List.forall_mem_nil _⟩

private theorem prime_1928745244171409 : Nat.Prime 1928745244171409 := by
  refine prime_of_lucasCheck (a := 3)
    (factorization := [(2, 4), (13, 1), (9272813673901, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, prime_9272813673901, List.forall_mem_nil _⟩

private theorem prime_7259797099061183477 : Nat.Prime 7259797099061183477 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (941, 1), (1928745244171409, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, prime_1928745244171409, List.forall_mem_nil _⟩

private theorem prime_2584487767265781317813 : Nat.Prime 2584487767265781317813 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (89, 1), (7259797099061183477, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, prime_7259797099061183477, List.forall_mem_nil _⟩

private theorem prime_3819663927398918131021 : Nat.Prime 3819663927398918131021 := by
  refine prime_of_lucasCheck (a := 6)
    (factorization := [(2, 2), (3, 2), (5, 1), (19, 1), (113, 1), (755057, 1), (13090036741, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    prime_13090036741, List.forall_mem_nil _⟩

private theorem prime_92691255082156974996979 : Nat.Prime 92691255082156974996979 := by
  refine prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (31, 1), (467, 1), (16447, 1), (64881703735777, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    prime_64881703735777, List.forall_mem_nil _⟩

private theorem prime_1125266252156850182658904441386709967 : Nat.Prime 1125266252156850182658904441386709967 := by
  refine prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3373, 1), (43670061551, 1), (3819663927398918131021, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, prime_43670061551, prime_3819663927398918131021,
    List.forall_mem_nil _⟩

private theorem prime_15778400344354997994418419698270088123916926905054652752758194827714659 : Nat.Prime 15778400344354997994418419698270088123916926905054652752758194827714659 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (53, 1), (475709467, 1), (92691255082156974996979, 1),
      (1125266252156850182658904441386709967, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_475709467,
    prime_92691255082156974996979, prime_1125266252156850182658904441386709967,
    List.forall_mem_nil _⟩

theorem blsBasePrime_prime : blsBasePrime.Prime := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 2), (11, 1), (23, 1), (47, 1), (10177, 1), (859267, 1), (52437899,
      1), (2584487767265781317813, 1),
      (15778400344354997994418419698270088123916926905054652752758194827714659, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
    norm_num, prime_52437899, prime_2584487767265781317813,
    prime_15778400344354997994418419698270088123916926905054652752758194827714659,
    List.forall_mem_nil _⟩

instance : Fact blsBasePrime.Prime := ⟨blsBasePrime_prime⟩

end DeviceBinding.AcceptedTranscript

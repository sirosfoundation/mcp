-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.ScalarMultiplication
public import DeviceBinding.Transfer
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

/-! # Primality certificates for the annex scalar fields

Each Lucas certificate gives a primitive root and the factorization of `p - 1`.
The kernel checks the arithmetic and the primality of the listed factors.
-/

public section

namespace DeviceBinding

open Mathlib.Tactic.Primality (prime_of_lucasCheck)

private theorem prime_52437899 : Nat.Prime 52437899 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (43, 1), (609743, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_63690073 : Nat.Prime 63690073 := by
  refine prime_of_lucasCheck (a := 7)
    (factorization := [(2, 3), (3, 1), (2653753, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_254760293 : Nat.Prime 254760293 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (63690073, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, prime_63690073, List.forall_mem_nil _⟩

theorem blsOrder_prime : blsOrder.Prime := by
  refine prime_of_lucasCheck (a := 7)
    (factorization := [(2, 32), (3, 1), (11, 1), (19, 1), (10177, 1), (125527, 1), (859267, 1),
      (906349, 2), (2508409, 1), (2529403, 1), (52437899, 1), (254760293, 2)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
    norm_num, by norm_num, by norm_num, by norm_num, prime_52437899, prime_254760293,
    List.forall_mem_nil _⟩

private theorem prime_204061199 : Nat.Prime 204061199 := by
  refine prime_of_lucasCheck (a := 11)
    (factorization := [(2, 1), (11, 1), (23, 1), (107, 1), (3769, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_34282281433 : Nat.Prime 34282281433 := by
  refine prime_of_lucasCheck (a := 17)
    (factorization := [(2, 3), (3, 1), (7, 1), (204061199, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_204061199, List.forall_mem_nil _⟩

private theorem prime_66417393611 : Nat.Prime 66417393611 := by
  refine prime_of_lucasCheck (a := 6)
    (factorization := [(2, 1), (5, 1), (53, 1), (173, 1), (197, 1), (3677, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    List.forall_mem_nil _⟩

private theorem prime_11290956913871 : Nat.Prime 11290956913871 := by
  refine prime_of_lucasCheck (a := 13)
    (factorization := [(2, 1), (5, 1), (17, 1), (66417393611, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_66417393611, List.forall_mem_nil _⟩

private theorem prime_46076956964474543 : Nat.Prime 46076956964474543 := by
  refine prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (23, 1), (18169, 1), (78283, 1), (704251, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_774023187263532362759620327192479577272145303 : Nat.Prime 774023187263532362759620327192479577272145303 := by
  refine prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 2), (2411, 1), (34282281433, 1), (11290956913871, 1),
      (46076956964474543, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, prime_34282281433, prime_11290956913871,
    prime_46076956964474543, List.forall_mem_nil _⟩

private theorem prime_835945042244614951780389953367877943453916927241 : Nat.Prime 835945042244614951780389953367877943453916927241 := by
  refine prime_of_lucasCheck (a := 11)
    (factorization := [(2, 3), (3, 3), (5, 1), (774023187263532362759620327192479577272145303,
      1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num,
    prime_774023187263532362759620327192479577272145303, List.forall_mem_nil _⟩

theorem tomOrder_prime : tomOrder.Prime := by
  refine prime_of_lucasCheck (a := 6)
    (factorization := [(2, 1), (3, 1), (5, 2), (17, 1), (257, 1), (641, 1), (1531, 1), (65537, 1),
      (490463, 1), (6700417, 1), (835945042244614951780389953367877943453916927241, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
    norm_num, by norm_num, by norm_num, by norm_num,
    prime_835945042244614951780389953367877943453916927241, List.forall_mem_nil _⟩

private theorem prime_187019741 : Nat.Prime 187019741 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (5, 1), (9350987, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_311245691 : Nat.Prime 311245691 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (5, 1), (7, 1), (17, 1), (29, 2), (311, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    List.forall_mem_nil _⟩

private theorem prime_622491383 : Nat.Prime 622491383 := by
  refine prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (311245691, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, prime_311245691, List.forall_mem_nil _⟩

private theorem prime_1002328039319 : Nat.Prime 1002328039319 := by
  refine prime_of_lucasCheck (a := 19)
    (factorization := [(2, 1), (126241, 1), (3969899, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_191039911 : Nat.Prime 191039911 := by
  refine prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 1), (41, 1), (155317, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_208150935158385979 : Nat.Prime 208150935158385979 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (11, 1), (43, 1), (127, 1), (3023, 1), (191039911, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    prime_191039911, List.forall_mem_nil _⟩

private theorem prime_2624747550333869278416773953 : Nat.Prime 2624747550333869278416773953 := by
  refine prime_of_lucasCheck (a := 7)
    (factorization := [(2, 6), (3, 2), (1297, 1), (16879, 1), (208150935158385979, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_208150935158385979,
    List.forall_mem_nil _⟩

theorem p256Order_prime : p256Order.Prime := by
  refine prime_of_lucasCheck (a := 7)
    (factorization := [(2, 4), (3, 1), (71, 1), (131, 1), (373, 1), (3407, 1), (17449, 1), (38189,
      1), (187019741, 1), (622491383, 1), (1002328039319, 1), (2624747550333869278416773953, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
    norm_num, by norm_num, prime_187019741, prime_622491383, prime_1002328039319,
    prime_2624747550333869278416773953, List.forall_mem_nil _⟩

instance : Fact blsOrder.Prime := ⟨blsOrder_prime⟩
instance : Fact tomOrder.Prime := ⟨tomOrder_prime⟩
instance : Fact p256Order.Prime := ⟨p256Order_prime⟩

end DeviceBinding

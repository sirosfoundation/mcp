-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateComparisonClient

/-! # Preserving the joint history of both shared plugins

The left core may change its address type, program and private
randomness. DATE and pseudonym form one arbitrary adaptive client,
including their correlated inputs and cross-queries. Conditional on
the fixed common input this client does not inspect the core result.
An initial table need only agree on the plugin part. -/

namespace DeviceBinding.DatePm
open Socket Socket.Credential OracleImage OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
abbrev Payload := Fin 2 × ByteArray
abbrev Address (A : Type) := A ⊕ Payload
abbrev Client (A Out : Type) := OracleComp (unifSpec + (A →ₒ FieldWord)) Out

def partition (A : Type) : Partition A Payload (Address A) where
  left := Sum.inl
  right := Sum.inr
  read := id
  l _ := rfl
  r _ := rfl
  cover := by rintro (_|_) <;> rfl

variable {A B α β γ : Type} [DecidableEq A] [DecidableEq B]
  (σ : Cache (Address A) FieldWord) (τ : Cache (Address B) FieldWord)

def Consistent := project (partition A).right σ = project (partition B).right τ

theorem core_update (h : Consistent σ τ)
    (a : A) (b : B) (u v : Option FieldWord) :
    Consistent (Function.update σ (.inl a) u) (Function.update τ (.inl b) v) := by
  unfold Consistent
  rw [outside _ σ (.inl a) u (fun _ => by simp [partition]),
      outside _ τ (.inl b) v (fun _ => by simp [partition])]
  exact h

theorem same_client (h : Consistent σ τ) (P : Client Payload γ) :
    (fun z => (z.1,project (partition A).right z.2)) <$>
      (simulateQ roImpl (simulateQ (translate (partition A).right) P)).run σ =
    (fun z => (z.1,project (partition B).right z.2)) <$>
      (simulateQ roImpl (simulateQ (translate (partition B).right) P)).run τ := by
  have inj (W : Type) : Function.Injective (partition W).right := fun _ _ e => Sum.inr.inj e
  unfold Consistent at h
  rw [OracleImage.run _ (inj A),OracleImage.run _ (inj B),h]

theorem after_core (h : Consistent σ τ) (P : Client A α) (Q : Client B β)
    (T : Client Payload γ) :
    (fun z => (z.1.2,project (partition A).right z.2)) <$>
      (simulateQ roImpl ((partition A).play P T)).run σ =ᵈ
    (fun z => (z.1.2,project (partition B).right z.2)) <$>
      (simulateQ roImpl ((partition B).play Q T)).run τ := by
  refine (DateComparison.date_after_core (partition A) σ P T).trans ?_
  unfold Consistent at h
  rw [h]
  exact (DateComparison.date_after_core (partition B) τ Q T).symm

/-- The shared input may itself be sampled, and is retained verbatim. -/
theorem joint {W : Type} (h : Consistent σ τ) (D : ProbComp W)
    (P : W → Client A α) (Q : W → Client B β) (T : W → Client Payload γ) :
    (D >>= fun w => (fun z => (w,z.1.2,project (partition A).right z.2)) <$>
      (simulateQ roImpl ((partition A).play (P w) (T w))).run σ) =ᵈ
    (D >>= fun w => (fun z => (w,z.1.2,project (partition B).right z.2)) <$>
      (simulateQ roImpl ((partition B).play (Q w) (T w))).run τ) := by
  apply EvalDistEq.bind_right
  intro w
  simpa only [Functor.map_map,Function.comp_def] using
    (after_core σ τ h (P w) (Q w) (T w)).map (Prod.mk w)

end DeviceBinding.DatePm

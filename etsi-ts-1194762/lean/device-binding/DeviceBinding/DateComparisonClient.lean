-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.DateComparisonOracle
import Socket.Credential.OraclePartition

/-! # Exact DATE projection for independent logical clients

The full initial and resulting tables retain both parts. A fixed caller
can condition both programs on public data, but the result does not move
a challenge-dependent message from one program to the other. -/

namespace DeviceBinding.DateComparison
open Star Socket Socket.Credential OracleImage OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

def bbsPartition : Partition ByteArray ByteArray BbsDate.Addresses where
  left v := (0,v)
  right := bbs
  read z := if z.1 = 0 then .inl z.2 else .inr z.2
  l _ := rfl
  r _ := rfl
  cover := by rintro ⟨i,v⟩; fin_cases i <;> rfl

variable {L N D : ℕ} {GT : Type}
local notation "Payload" => (PSDate.Core L N D × PSDate.First GT N D)
local notation "Address" => PSDate.Address GT L N D

def psPartition : Partition Payload ByteArray Address where
  left := Sum.inl
  right := ps
  read := id
  l _ := rfl
  r _ := rfl
  cover := by rintro (_|_) <;> rfl

variable {A B H R α β : Type} [DecidableEq H] [DecidableEq A] [DecidableEq B] [SampleableType R]

theorem date_after_core (p : Partition A B H) (σ : Cache H R)
    (P : OracleComp (unifSpec + (A →ₒ R)) α) (Q : OracleComp (unifSpec + (B →ₒ R)) β) :
    (fun z => (z.1.2,project p.right z.2)) <$> (simulateQ roImpl (p.play P Q)).run σ =ᵈ
      (simulateQ roImpl Q).run (project p.right σ) := by
  rw [p.play_law]
  simp only [map_bind,map_pure,(p.sections _ _).2]
  refine (EvalDistEq.bind_const _ _).trans ?_
  change (_ >>= pure) =ᵈ _
  rw [bind_pure]

theorem swapCore [DecidableEq Payload] [DecidableEq Address] {a b d : Type}
    (σ : Cache BbsDate.Addresses FieldWord) (τ : Cache Address FieldWord)
    (h : Consistent σ τ)
    (P : OracleComp (unifSpec + (ByteArray →ₒ FieldWord)) a)
    (Q : OracleComp (unifSpec + (Payload →ₒ FieldWord)) b)
    (T : OracleComp (unifSpec + (ByteArray →ₒ FieldWord)) d) :
    (fun z => (z.1.2,project bbsPartition.right z.2)) <$>
      (simulateQ roImpl (bbsPartition.play P T)).run σ =ᵈ
    (fun z => (z.1.2,project (psPartition (L := L) (N := N) (D := D) (GT := GT)).right z.2)) <$>
      (simulateQ roImpl (psPartition.play Q T)).run τ := by
  refine (date_after_core bbsPartition σ P T).trans ?_
  have eq : project bbsPartition.right σ = project psPartition.right τ := h
  rw [eq]
  exact (date_after_core psPartition τ Q T).symm

end DeviceBinding.DateComparison

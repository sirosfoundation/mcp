-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.ThreeFamily

/-! Six signed field positions. The principal layout uses three distinct
coordinates. The two overlap cases deliberately change coefficient order. -/

namespace DeviceBinding.DatePm.Three
open Socket Star AcceptedTranscript AcceptedTranscript.FourWallet
open SharpVec.WithPm AnonymousEnrollment
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable (p : Parameters) (n : Nonce)
    (gens : Socket.Credential.SharpVec.Bases BlsG1 6)
    (issuer : BlsG1) (domain : Octets)

local notation "K" => (keyed (Disjoint.ps p) gens issuer domain)
local notation "D" => (Disjoint.ps p)
local notation "B" => (Disjoint.bbs p n)

theorem principal :
    SameConfig B D ∧
    (B).indexes (B).date.position = (K).layout.pos (K).date.position ∧
    (D).pos (D).date.position = (K).layout.pos (K).date.position ∧
    (K).layout.pos (K).date.position = 1 ∧
    (B).indexes ∘ (B).pm.positions = ![2,3] ∧
    (D).pos ∘ (D).pm.positions = ![2,3] ∧
    (K).layout.pos ∘ (D).pm.positions = ![2,3] ∧
    (∀ i, (K).layout.pos (K).date.position ≠ (K).layout.pos ((D).pm.positions i)) ∧
    (∀ m, admits K (D).pm m ↔ (B).admits m) := by
  obtain ⟨_,_,bo,po,disj,_⟩ := Disjoint.layout p n
  refine ⟨Disjoint.same p n,rfl,rfl,rfl,bo,po,po,?_,?_⟩
  · exact distinct (K).date (D).pm (K).layout.pos
      (List.nodup_ofFn.mp (K).layout.unique) disj
  · intro m
    constructor
    · exact fun h => ⟨h 0,h 1⟩
    · exact Disjoint.seeds m

local notation "J" => (keyed (Ordered.ps p) gens issuer domain)
local notation "M" => (Example.pmPort p)
local notation "U" => (keyed (Example.ps p) gens issuer domain)
local notation "P" => (Example.pmPort p)

theorem overlap (q : Input 2) (m : Fin 6 → BLSScalar × BLSScalar) :
    SameConfig (Ordered.bbs p n) (Ordered.ps p) ∧
    (J).layout.pos (J).date.position = 1 ∧
    (J).layout.pos ∘ (M).positions = ![2,1] ∧
    (q.pm M).commitments 1 = (q.date (J).date).commitment ∧
    (m ∘ (J).layout.pos ∘ (M).positions) 1 = m ((J).layout.pos (J).date.position) := by
  have lay := Ordered.layout p n
  exact ⟨Ordered.same p n,rfl,lay.2.2.2.1,q.shared (J).date M (J).layout.pos m 1 lay.2.2.2.2.1.symm⟩

theorem permuted (q : Input 2) (m : Fin 6 → BLSScalar × BLSScalar) :
    SameConfig (Example.bbs p n) (Example.ps p) ∧
    (U).layout.pos (U).date.position = 2 ∧
    (U).layout.pos ∘ (P).positions = ![1,2] ∧
    (q.pm P).commitments 1 = (q.date (U).date).commitment ∧
    (m ∘ (U).layout.pos ∘ (P).positions) 1 = m ((U).layout.pos (U).date.position) := by
  have lay := Example.layout p n
  exact ⟨Example.same p n,rfl,lay.2.2.2.1,q.shared (U).date P (U).layout.pos m 1 lay.2.2.2.2.1.symm⟩

end DeviceBinding.DatePm.Three

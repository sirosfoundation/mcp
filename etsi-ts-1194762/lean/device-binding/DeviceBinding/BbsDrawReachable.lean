-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDrawTrace

/-! The duplicated successful requests, refusal, distinct final request
and precise newest-first log occur with positive probability. The only
guards are on the issuer scalar and two BBS numerators. -/

namespace DeviceBinding.BbsDraw
open Star Socket Socket.Credential AnonymousEnrollment OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G H Chal Out : Type} {L P : ℕ} [AddCommGroup G] [Module BLSScalar G]
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer BLSScalar G L}
  (X : PairSocket BLSScalar G L P S I)

local notation "R" => signer X

variable (k : I.K)
local notation "Messages" => Fin L → BLSScalar
local notation "Send" => unifSpec + Issuance.Send BLSScalar G BLSScalar L


private theorem avoid (bad : Finset BLSScalar) (few : bad.card ≤ 3) :
    ∃ e : BLSScalar, e ∉ bad := by
  by_contra! h
  have full : (Finset.univ : Finset BLSScalar) ⊆ bad := fun i _ => h i
  have small := (Finset.card_le_card full).trans few
  rw [Finset.card_univ,ZMod.card] at small
  exact (by decide : ¬ blsOrder ≤ 3) small

theorem two_tickets (x : BLSScalar) :
    ∃ a b : BLSScalar, a ≠ 0 ∧ x + a ≠ 0 ∧ b ≠ 0 ∧ x + b ≠ 0 ∧ a ≠ b := by
  obtain ⟨a,ha⟩ := avoid {0,-x} (by
    have := Finset.card_insert_le (0 : BLSScalar) {-x}
    simp only [Finset.card_singleton] at this
    omega)
  obtain ⟨b,hb⟩ := avoid (insert a {0,-x}) (by
    have := Finset.card_insert_le (0 : BLSScalar) {-x}
    have := (Finset.card_insert_le a {0,-x}).trans (Nat.add_le_add_right this 1)
    simpa using this)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha hb
  exact ⟨a,b,ha.1,fun e => ha.2 (eq_neg_of_add_eq_zero_right e),hb.2.1,
    fun e => hb.2.2 (eq_neg_of_add_eq_zero_right e),Ne.symm hb.1⟩

theorem four_calls (m u : Fin L → BLSScalar)
    (key : I.sk k ≠ 0)
    (first : Bm X.sg (I.dom (I.pk k)) m ≠ 0)
    (last : Bm X.sg (I.dom (I.pk k)) u ≠ 0) :
    ∃ sx sy sz : G × BLSScalar,
    sx ≠ sy ∧ ([some sx,none,some sy,some sz],[u,m,m]) ∈ support (do
      let tape ← ((R).install 4).initial k
      let result ← (simulateQ (((R).install 4).signImpl k) (transcript m u)).run (tape,[])
      pure (result.1,result.2.2)) := by
  obtain ⟨a,b,ha,hda,hb,hdb,ne⟩ := two_tickets (I.sk k)
  exact ⟨_,_,_,duplicate_reachable X k m u a b a _ _ _
    (accepts X k m a key ha hda first).1 (accepts X k m b key hb hdb first).1
    (accepts X k u a key ha hda last).1 ne⟩

end DeviceBinding.BbsDraw

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AnonymousTwoEnrollmentIssuance
import Socket.Credential.BbsGame
import Socket.Credential.FreshPrefix

/-! # A BBS core with an independent ticket per forwarded request

This is an issuer variant using the registered BBS equation. In particular
its fresh exponents are not the deployed deterministic signing hash.
-/

namespace DeviceBinding.BbsDraw
open Star Socket Socket.Credential AnonymousEnrollment OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G H Chal Out : Type} {L P : ℕ} [AddCommGroup G] [Module BLSScalar G]
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer BLSScalar G L}
  (X : PairSocket BLSScalar G L P S I)

noncomputable def exponents : ProbComp BLSScalar :=
  (fun r : Fin blsOrder => (r.val : BLSScalar)) <$> ($ᵗ (Fin blsOrder))

noncomputable def signer : FreshSigner (Bbs.scheme X) G BLSScalar BLSScalar where
  keyGen := I.keyGen
  draw _ := exponents
  reply k dom e v := checkedBbsSign X.sg dom (I.sk k) e v

local notation "R" => signer X

theorem supports (e : BLSScalar) : e ∈ support exponents := by
  rw [exponents,support_map]
  exact ⟨⟨e.val,ZMod.val_lt e⟩,by simp,ZMod.natCast_zmod_val e⟩

theorem accepts (k : I.K) (m : Fin L → BLSScalar) (e : BLSScalar)
    (key : I.sk k ≠ 0) (good : e ≠ 0) (den : I.sk k + e ≠ 0)
    (nz : Bm X.sg (I.dom (I.pk k)) m ≠ 0) :
    let a := (I.sk k + e)⁻¹ • Bm X.sg (I.dom (I.pk k)) m
    (R).returns k e m = some (a,e) ∧ (Bbs.scheme X).verifies k (I.dom (I.pk k)) m (a,e) :=
  checkedBbsSign_success X.sg (I.dom (I.pk k)) (I.sk k) e m key good den nz

theorem refuses (k : I.K) (m : Fin L → BLSScalar) :
    (R).returns k 0 m = none := by
  classical
  simp [FreshSigner.returns,signer,checkedBbsSign]

theorem sound (k : I.K) (m : Fin L → BLSScalar) (e : BLSScalar)
    (sig : G × BLSScalar) (ok : (R).returns k e m = some sig) :
    e = sig.2 ∧ e ≠ 0 ∧ I.sk k + e ≠ 0 ∧
      (Bbs.scheme X).verifies k (I.dom (I.pk k)) m sig := by
  classical
  change checkedBbsSign X.sg (I.dom (I.pk k)) (I.sk k) e m = some sig at ok
  unfold checkedBbsSign at ok
  dsimp only at ok
  split at ok
  · contradiction
  next guards =>
    push Not at guards
    obtain ⟨key,good,den,nz⟩ := guards
    obtain rfl := Option.some.inj ok
    exact ⟨rfl,good,den,(accepts X k m e key good den nz).2⟩

end DeviceBinding.BbsDraw

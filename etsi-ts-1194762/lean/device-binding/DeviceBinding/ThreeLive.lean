-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.ThreeInputs
import DeviceBinding.SharpPmOne

/-! A common vector for the three honest signing and showing experiments.
Each experiment has its own key, nonce, digest and error budget. No common
distribution of complete credentials is asserted. -/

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


open OracleComp OracleSpec ENNReal
open SharpVec.Honest (Setup)
open DeviceBinding.DatePm.Disjoint
variable {GT I : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  [DecidableEq (PSDatePm.Address GT 6 3 1)] [SampleableType I]
  (base : {b : BlsG1 // b ≠ 0}) (pack : I → PluginNonce)
  (d : BindingDigest) (draw : ProbComp Nonce) (digest : Nonce → BindingDigest)
  (x : BLSScalar) (challenge : ProbComp PluginNonce) (hash : SharpVec.Digest 6 3 1)
  [DecidableEq (SharpVec.Address 6 3 1)] (σ : SharpVec.Honest.Table 6 3 1) (τ : Last.Table)

local notation "X" => PSDatePm.Config.pair D pair
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig D) pair base

theorem shared_vector (setup : Setup K x) :
    ∃ (m : Fin 6 → BLSScalar) (h : BLSScalar),
      m 1 = 7 ∧ m 2 ≠ m 3 ∧ h ≠ 0 ∧
      (B).admits m ∧ (D).Ready m ∧
      Show.polynomial K (D).pm m = (D).polynomial ((D).encode ∘ m) ∧
      Pr{let z ← firstAttempt p m draw digest false}[¬ allGood p m pair z] ≤
        (2 ^ 250 : ℝ≥0∞)⁻¹ ∧
      Pr{let z ← (D).tapes >>= fun t => Socket.Credential.Pair.onlineOriginal X J
          ((D).issueAndPresent pair p.cyclic m pack d t)}[¬ ((X).Accepted
            ((D).binds (fun i => (pack i).val)) z ∧ z.2.1 = [m])] ≤
        (blsOrder : ℝ≥0∞)⁻¹ ∧
      Pr{let z ← Show.one K hash (D).pm p.cyclic x policySix m (h • gens.holderBase) h challenge σ τ}[Show.delivered K x policySix m (h • gens.holderBase) z] = (1 - SharpDate.Honest.fee) ^ 6 := by
  obtain ⟨m,_,_,diff,one,ready,admitted,_,_,num,_⟩ := feasible p n
  obtain ⟨h,hh⟩ := usable p gens issuer domain x setup m ready
  refine ⟨m,h,one,diff,hh.holder,admitted,ready,rfl,
    Disjoint.failure p m draw digest false pair ready num,
    (D).liveCompleteness pair base p.cyclic m pack d ready,?_⟩
  exact Show.one_exact K hash (D).pm p.cyclic x policySix m _ h challenge σ τ setup hh
    ⟨Disjoint.seeds m admitted,ready.count,ready.op,ready.bp,ready.nz,ready.diff⟩

end DeviceBinding.DatePm.Three

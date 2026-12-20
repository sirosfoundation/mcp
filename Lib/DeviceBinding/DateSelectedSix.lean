-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateIssuance
import DeviceBinding.DateSelectedView
import DeviceBinding.FourWalletRecovery

/-! # The common six-message record and a fresh 32-byte nonce

Fixed provisioned BBS key, sampled PS key and dynamic context.
One BBS signing call and wallet attempt, and one PS signing call
in the actual online game. PS recovery is for every fixed tape.
Its exact simulation uses fresh uniform tapes and an empty table.
No acceptance condition filters either original. -/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Challenge := Fin (2 ^ 256)
def nonce (i : Challenge) : Nonce := ⟨recoveryNonce i,recoveryNonce_size i⟩
def packed (i : Challenge) : PluginNonce :=
  ⟨octets (recoveryNonce i),by
    have length : (octets (recoveryNonce i)).length = 32 :=
      Array.length_toList.trans (recoveryNonce_size i)
    omega⟩

theorem packed_injective : Function.Injective (fun i => (packed i).val) := by
  intro i j h
  apply recoveryNonce_injective
  change octets (recoveryNonce i) = octets (recoveryNonce j) at h
  simpa only [bytes_octets] using congrArg bytes h

def config (p : Parameters) := (DatePm.Ordered.ps p).toConfig

variable (p : Parameters)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  [DecidableEq (PSDate.Address GT 6 2 1)]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0})

theorem installed (pk : VectorKey) : ByIssuer.install (config p) contextPs pk = pp p pk := rfl

theorem same_nonce (i : Challenge) (M : Record) :
    (input p (nonce i) M 0).ds.nonce = packed i := rfl

local notation "C" => config p
local notation "X" => ByIssuer.pair C contextPs e
local notation "J" => PSDate.Config.signer C e base
local notation "R" => ByIssuer.slot C contextPs e

def live (M : Record) (t : (C).Tape) :=
  ByIssuer.client C contextPs e p.cyclic M packed (recipePs p.digest) t

theorem joint (gen : Function.Surjective fun a : BLSScalar => a • base.val) :
    ∃ M : Record, M 1 = 1 ∧ M 2 ≠ M 1 ∧ (∀ n, (bb p n).admits M) ∧
      (C).admits M ∧
      Pr{let z ← signBbs p M (nonce <$> ($ᵗ Challenge)) e}[¬ bbsOK p M z] ≤
        (2 ^ 250 : ℝ≥0∞)⁻¹ ∧
      (∀ t : (C).Tape,
        let A := live p e M t
        Pr{let z ← (X).onlineOriginal J A}[
          (X).Accepted (PSDate.Config.binds (fun i => (packed i).val)) z ∧
          z.2.1 = [M] ∧ z.2.2.2.1.1.digest =
            digestAt p.digest (contextPs (PS.publicKey p.bp₂ z.1))
              (packed z.2.2.1) z.2.2.2.1.1.commitments] = 1 ∧
        Pr{let z ← (X).onlineRetained J A 2}[
          ¬ (R).IssuedDate z.1 ∨ z.1.1.2.1 ≠ [M] ∨
            z.1.1.2.2.2.1.1.digest ≠
              digestAt p.digest (contextPs (PS.publicKey p.bp₂ z.1.1.1))
                (packed z.1.1.2.2.1) z.1.1.2.2.2.1.1.commitments] ≤
            (4 * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (X).onlineScans J A 2 ∧
        expRuns ((X).onlineRetained J A 2) ≤ 5) ∧
      ByIssuer.observed C contextPs e base p.cyclic M packed (recipePs p.digest) =ᵈ
        ByIssuer.simulator C contextPs e base p.cyclic packed (recipePs p.digest) (M ∘ (C).rev) := by
  obtain ⟨M,_,_,diff,one,ready,adm,_,_,num,_⟩ := DatePm.Ordered.feasible p (nonce 0)
  refine ⟨M,one,diff,fun _ => adm,ready.admits,?_,fun t => ?_,?_⟩
  · exact (bbs_first p M _ e ready num).trans
      ((add_le_add le_rfl le_self_add).trans (DatePm.six 2 (by decide)))
  · exact ⟨ByIssuer.actual C contextPs e base p.cyclic M packed (recipePs p.digest) t
      ready.admits ready.lo ready.hi,
      ByIssuer.retained C contextPs e base p.cyclic M packed (recipePs p.digest) t
        ready.admits ready.lo ready.hi packed_injective⟩
  · exact ByIssuer.exact_view C contextPs e base p.cyclic M packed (recipePs p.digest)
      ready.admits ready.lo ready.hi gen

end DeviceBinding.DateComparison.Six

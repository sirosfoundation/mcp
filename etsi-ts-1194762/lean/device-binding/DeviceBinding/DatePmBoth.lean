-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmEligible
import DeviceBinding.PSDatePmDirectLive

/-! # Jointly eligible native BBS and PS signing examples

The common attribute at index one is the DATE input and the
coefficient of degree one. The second coefficient in signed order
is the constant coefficient. This is a typed test of the two ports.
The Annex requires separate attribute types. -/

namespace DeviceBinding.DatePm.Ordered
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)
open AcceptedTranscript.G2 BbsVectorPrivacy
variable (M : Fin 6 → BLSScalar) (d : BindingDigest)
local notation "B" => BbsDatePm.Config.toConfig (bbs p n)
variable {GT I : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  [DecidableEq (PSDatePm.Address GT 6 2 1)] [SampleableType I]
  (base : {b : BlsG1 // b ≠ 0}) (pack : I → PluginNonce)
open OracleComp OracleSpec ENNReal
open BbsDatePm.Config (empty)
local notation "P" => ps p
local notation "X" => PSDatePm.Config.pair P pair
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig P) pair base

theorem both :
    ∃ (M : Fin 6 → BLSScalar) (a : BlsG1) (e : BLSScalar),
      M 2 ≠ M 1 ∧ M 1 = 1 ∧
      checkedBbsSign p.gen p.domain p.x e M = some (a,e) ∧
      (bbs p n).nym (single p n M d) (witness p n M a e) =
        (ps p).polynomial ((ps p).encode ∘ M) ∧
      Pr{let z ← (bbs p n).attempt (single p n M d) (witness p n M a e)
          ($ᵗ Pseudonym.Openings BLSScalar 2) empty}[¬ (bbs p n).Verified pair z] ≤
        BbsDate.Config.Single.allowance 5 2 + (blsOrder : ℝ≥0∞)⁻¹ ∧
      Pr{let z ← (P).tapes >>= fun t => Pair.onlineOriginal X J
          ((P).issueAndPresent pair p.cyclic M pack d t)}[¬ ((X).Accepted ((P).binds (fun i => (pack i).val)) z ∧ z.2.1 = [M])] ≤
        (blsOrder : ℝ≥0∞)⁻¹ := by
  obtain ⟨m,a,e,diff,one,ready,_,ne,_,num,signed,eq⟩ := feasible p n
  exact ⟨m,a,e,diff,one,signed,same_nym p n m d a e,
    (bbs p n).completeness _ _ pair (registered p n m d) p.x
      (eligible p n m d a e ready ne num eq) (valid p n m d a e ready),
    (ps p).liveCompleteness pair base p.cyclic m pack d ready⟩

end DeviceBinding.DatePm.Ordered

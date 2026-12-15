-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnBoth
import DeviceBinding.PSFourOwnJointSupport

/-! # One nonvacuous choice of device, parameters and nonce law for both wallets -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

open AnonymousEnrollment G9 G2 G1
local notation "coins" => (issuedNonce <$> ($ᵗ Fin (2^256) : ProbComp _))

/-- The nonce is sampled once. The PS presentation is typed, the BBS
presentation is serialized. They retain separate keys and oracle tables. -/
theorem jointWallets [DecidableEq GT]
    (bp₁ : BlsG1) (bp₂ : BlsG2) (gen : SigGens BlsG1 6) (ped : PedGens BlsG1)
    (bpRead : readBlsG1 false (bytes pseudonymBasePointOctets) = some bp₁)
    (bp_ne : bp₂ ≠ 0)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • ped.Y1))
    (distinct : ((gen.Q1 :: List.ofFn gen.H).all (fun point => point != 0 && point != gen.P1)) = true ∧
      (gen.Q1 :: List.ofFn gen.H).Nodup) :
    ∃ (q : Parameters) (key : {s : P256Scalar // s ≠ 0}) (ex : BLSScalar),
      q.Signable key ex ∧ FourWalletRetry.SmallSaltFibres q.digest ∧
      ∀ direct : Bool,
        let w := credential key q.gen q.domain q.x ex
        let ps := fromBbs q
        let joint := compareWallets key e base q (fun _ => ex) direct
        (Pr{let z ← joint}[¬ (Verifies ps e z.1 ∧ z.2 = true)] ≤
          (2 ^ 123 : ℝ≥0∞)⁻¹ + (maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹)) ∧
        ∃ v ∈ support (expose ps key <$> live ps key e base coins direct),
          ∃ m : Nonce, bytes v.2.1.val = m.val ∧ Verifies ps e v ∧
            true ∈ support (registeredCheck key e q (fun _ => ex) m) ∧
            policy.issue (configuredCoreIssuer _ (q.signingKey m) (fun _ => ex)) () (rawMessages key) =
              some (w.signaturePoint,w.signatureExponent) := by
  obtain ⟨q,key,ex,ok,small,all⟩ :=
    bothCores e base bp₁ bp₂ gen ped bpRead bp_ne cyclic distinct
  have salt : ∀ m : Nonce,
      FourWalletRetry.FrameSaltFibres (q.context policy.readDisclosed m) q.digest := by
    intro m D _ T body _
    exact small (FourWalletRetry.saltPrefix body)
  have psSalt : ∀ i ∈ support coins, SaltBound (fromBbs q) i :=
    fun i _ => salt_of_small (fromBbs q) small i
  refine ⟨q,key,ex,ok,small,fun direct => ?_⟩
  obtain ⟨v,hv,m,eq,g,h⟩ :=
    compare_supported key e base q (fun _ => ex) direct ok salt psSalt
  exact ⟨shared_nonce_failure key e base q (fun _ => ex) direct ok salt psSalt,
    v,hv,m,eq,g,h,(all m).1⟩

end DeviceBinding.PSFour.Typed.Six

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRegistration
import DeviceBinding.FourWalletRetry

/-! # The fresh typed fixture admits the genuine device prover

The digest hypothesis is scoped to the new signing frames, including
every possible sampled blinding. It cannot be discharged merely by
pointing to the different credential-envelope theorem. -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open G1 G2 FourWalletRetry SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

theorem admitsDevice : Admitted C W :=
  admissible request domain p.pg 128 32 p.digest n (messages d) r d p.cyclic
    (signingKeyEnrollment 128 (Or.inr (Or.inr rfl)) d) (messages_limbs d)

def SaltBound : Prop :=
  ∀ (points : Fin 6 → BlsG1) (T : Fin 4 → TomPoint) (b : DeviceSignatureSalt → ByteArray),
    (∀ s, frameAt request domain points T s n = some (b s)) →
    (Finset.univ.filter fun s => deviceSignatureRepresentative (p.digest (b s)) = 0).card ≤ 2 ^ 255

theorem retry_le (salt : SaltBound p n)
    (U : Fin (C).stmt.commitments.length → TomPoint) :
    retryFailure C W U ^ (C).cap ≤ signerTail := by
  refine (cappedRetryFailure_le C W (admitsDevice p d n r).secretNonzero U).trans
    (signerTail_le ?_)
  rw [zeroRepresentativeMass, SampleableType.prEvent_uniformSample, Fintype.card_fin]
  have countSalt := salt pts (U ∘ Fin.cast (count request domain pts p.pg 128 32 p.digest n
    (cfg := cfg)).symm) ((C).message U)
    (fun s => message request domain pts s p.pg 128 32 p.digest n fits U)
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr countSalt) _).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

theorem device_abort_le (salt : SaltBound p n)
    (cache : Cache Key (MixedChallenge .sharedBit (C).stmt.commitments.length cfg.reps cfg.bc)) :
    Pr{let o ← realMixed registeredDevicePointEncoding C W cache}[SharedBitFSPrivacy.aborts o.view] ≤
      3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  apply le_trans (realMixed_abort_le registeredDevicePointEncoding C W cache
    (admitsDevice p d n r).limbed signerTail (fun _ => retry_le p d n r salt _))
  change signerTail + (((List.ofFn (pts ∘ request.corePosition)).length * cfg.reps : ℕ) *
    transferMaskLoss cfg) ^ 32 ≤ _
  rw [List.length_ofFn]
  refine (add_le_add le_rfl transfer_le).trans_eq ?_
  unfold signerTail
  ring

end DeviceBinding.PSFour.Typed.Six

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalApplication
import DeviceBinding.SigningMixedLive

/-! # The registered four-slot verifier against one live signer -/

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec Socket

set_option exponentiation.threshold 1024

variable {G1 Tom Out : Type} {limbs coreCount : ℕ} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (device : CanonicalDevicePort codec Out)
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "DeviceView" => DeviceAnswer profile limbs cfg.reps cfg.bc
local notation "Log" => Signing.Log P256Scalar ByteArray

/-- The probability of a registered native win against one live signer is exactly the
probability used by the four-slot signing-aware positional theorem. The caller's
winning predicate can inspect the honest original run's log, including freshness. -/
theorem nativeSigningVerify_registered [DecidableEq Answer] [Inhabited DeviceView]
    (d : P256Scalar) (schemaWidth : ℕ) (W : Out × Log → Prop)
    (P : OracleComp
      (Signing.NativeMixedWithSigner (ByteArray × ByteArray) LogicalDeviceKey DeviceView P256Scalar ByteArray) Out)
    (q : ℕ) (hq : IsQueryBoundP P (fun t => Signing.isSignedNativeMixedQuery t = true) q) :
    let _ := p256ScalarModule order
    let S := setting (profile := profile) codec scalar device order messageHash pg GT HT ok
    let key := keys codec scalar device
    let guard := fun (o : Out) (log : Log) =>
      DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg ∧ W (o, log)
    let native := Signing.nativeSignedVerify key P (fun o log => nativeAccepts (profile := profile)
      codec scalar device order messageHash pg GT HT ok (fun o => guard o log) o)
    let padded := Signing.signingVerify S (Signing.decorateSignedMixed key P) (q + 4)
      (fun z => guard z.1.1 z.2)
    Pr{let b ← Signing.deviceRun p256XModOrder p256Generator messageHash d native}[b = true] =
      Pr{let b ← Signing.deviceRun p256XModOrder p256Generator messageHash d padded}[b = true] := by
  let _ := p256ScalarModule order
  dsimp only
  refine Signing.nativeSignedVerify_live_prEvent _ _ _ _ _ p256XModOrder p256Generator messageHash d q hq
    (setting_hashOf codec scalar device order messageHash pg GT HT ok) ?_
  intro o a log
  exact setting_restricted_accepts (profile := profile) codec scalar device order messageHash pg GT HT ok
    (fun o => DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg ∧ W (o, log)) o a

end DeviceBinding.CanonicalFourSlot

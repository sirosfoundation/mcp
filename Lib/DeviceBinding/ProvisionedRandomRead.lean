-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ProvisionedIssuerExecution
import DeviceBinding.RandomEnrollmentRead

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000


variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]



/-- Sample the enrolled P-256 secret once; then compute the BBS issuer
domain, issue credentials and inspect the original verifier output on one
lazy SHA table. The holder and enrollment phase receive only the public key. -/
noncomputable def randomProvisionedRead
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) : OracleComp Raw Bool := do
  let d ← liftComp (Signing.sampleSigningKey P256Scalar) Raw
  provisionIssuer payload fun a => enrolledReadVerifier (issuers a) (read a) d.val outsideShake signedIndex
    (signingKeyEnrollment cfg.bx width d).issuedLimbs (pre a) wallet []

omit [AddCommGroup G1] [Module BLSScalar G1] in
theorem randomProvisionedRead_eq
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache) :
    (Prod.fst <$> runPublic (randomProvisionedRead payload issuers read width outsideShake signedIndex pre wallet) cache) =
      (Signing.sampleSigningKey P256Scalar >>= fun d => Prod.fst <$> runPublic
        (provisionIssuer payload fun a => enrolledReadVerifier (issuers a) (read a) d.val outsideShake signedIndex
          (signingKeyEnrollment cfg.bx width d).issuedLimbs (pre a) wallet []) cache) := by
  have bind {A B : Type} (oa : OracleComp Raw A) (next : A → OracleComp Raw B) :
      runPublic (oa >>= next) cache = runPublic oa cache >>= fun z => runPublic (next z.1) z.2 := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  rw [randomProvisionedRead, bind, runPublic_lift_draw, bind_map_left, map_bind]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

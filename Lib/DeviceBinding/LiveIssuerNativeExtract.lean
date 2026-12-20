-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerExtract
import DeviceBinding.LiveIssuerKeyAverage

/-! # A four-slot BBS candidate for the physical issuer challenger

The native presentation client receives separate credential and device
signing ports. The BBS reduction simulates the randomized device itself.
It forwards eligible scalar credential vectors from every positional
lookup to its own BBS signing oracle, and reads the actual retained core
pair. The credential challenger alone owns the cumulative issuance log.
-/

namespace DeviceBinding.Signing.ReplayAuxiliary
open OracleComp OracleSpec

variable {E J K α : Type} {Aux : OracleSpec E} {Base : OracleSpec J} {Next : OracleSpec K}
def relayProgram (handler : QueryImpl Base (OracleComp Next)) : QueryImpl (Base + Aux) (OracleComp (Next + Aux))
  | .inl j => embed (handler j)
  | .inr e => (Next + Aux).query (.inr e)

theorem relayProgram_fixed (handler : QueryImpl Base (OracleComp Next)) (answers : (t : E) → Aux.Range t)
    (p : OracleComp (Base + Aux) α) :
    simulateQ (resolve answers) (simulateQ (relayProgram handler) p) =
      simulateQ handler (simulateQ (resolve answers) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t next ih =>
    cases t with
    | inl j =>
      simp only [simulateQ_bind, simulateQ_spec_query, relayProgram, resolve_embed, resolve]
      exact bind_congr ih
    | inr e =>
      simp only [simulateQ_bind, simulateQ_spec_query, relayProgram, resolve, pure_bind]
      exact ih (answers e)

variable {ScalarKey DeviceKey Device F Msg Out : Type} {n : Nat}
def decorateOpen (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (p : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg + Aux) Out) :
    OracleComp (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg + Aux) (Out × (Fin n → FieldWord × Device)) := do
  let o ← simulateQ (relayProgram translateSignedMixedImpl) p
  embed (decorateSignedMixed key (pure o))

theorem decorateOpen_fixed (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (p : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg + Aux) Out)
    (answers : (t : E) → Aux.Range t) :
    simulateQ (resolve answers) (decorateOpen key p) = decorateSignedMixed key (simulateQ (resolve answers) p) := by
  simp only [decorateOpen, simulateQ_bind, relayProgram_fixed, resolve_embed, decorateSignedMixed,
    translateSignedMixed, simulateQ_pure, pure_bind]

end DeviceBinding.Signing.ReplayAuxiliary

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket Star Signing.ReplayAuxiliary

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "S" => setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
local notation "X" => socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins

noncomputable def openCredentialExtract (pk : I.PK) (secret : P256Scalar)
    (client : I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L) (q : Nat) :=
  withDevice p256XModOrder p256Generator messageHash secret
    (fullExtract S (X).slot (decorateOpen (keys v.codec v.scalar v.device)
      (client pk (secret • p256Generator))) (q + 4))

theorem openCredentialExtract_resolve (k : I.K) (secret : P256Scalar)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (positions : Fin limbs → Fin L)
    (client : I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L) (q : Nat) :
    simulateQ (resolve (enrolledReply I k positions (registeredLimbs cfg.bx width (secret • p256Generator))))
      (openCredentialExtract (profile := profile) pg messageHash GT HT v (I.pk k) secret client q) =
      Signing.deviceRun p256XModOrder p256Generator messageHash secret
        (Signing.signingExtract S (X).slot (Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
          (compiledLiveProver (cfg := cfg) k width positions client (secret • p256Generator))) (q + 4)) := by
  rw [openCredentialExtract, withDevice_resolve, fullExtract_resolve, decorateOpen_fixed]
  unfold compiledLiveProver
  have handlers : resolve (enrolledReply I k positions (registeredLimbs cfg.bx width (secret • p256Generator))) =
      serveEnrolled (aux := Signing.NativeMixedWithSigner (ByteArray × ByteArray) LogicalDeviceKey
        (DeviceAnswer profile limbs cfg.reps cfg.bc) P256Scalar ByteArray) I k positions
        (registeredLimbs cfg.bx width (secret • p256Generator)) := by
    funext j
    cases j <;> rfl
  rw [handlers]

variable {B : Type}
omit [AddCommGroup G1] [Module BLSScalar G1] in
theorem externalCredential_output (k : I.K) (positions : Fin limbs → Fin L) (values : List Nat)
    (p : OracleComp (unifSpec + SignSpec BLSScalar G1 L) B) (initial : IssuedVectors L) :
    Prod.fst <$> (simulateQ (singleEnrollmentSignImpl I k positions values) p).run initial =
      simulateQ (resolve (enrolledReply I k positions values)) p := by
  induction p using OracleComp.inductionOn generalizing initial with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    cases t with
    | inl n =>
      change (do let s ← (fun a => (a,initial)) <$> (liftM (unifSpec.query n) : ProbComp _)
                 Prod.fst <$> (simulateQ (singleEnrollmentSignImpl I k positions values) (next s.1)).run s.2) = _
      rw [bind_map_left]
      exact bind_congr fun a => ih a initial
    | inr m =>
      rw [singleEnrollment_credentialReply]
      cases he : matchesIssuedDeviceValues positions values m <;> cases hs : I.sign k m <;>
        simp [resolve, enrolledReply, he, hs, ih]

end DeviceBinding.CanonicalFourSlot

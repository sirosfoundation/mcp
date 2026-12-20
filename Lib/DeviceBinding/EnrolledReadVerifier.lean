-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledSourceEvent

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer Rewinding
open CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000

/-- A deterministic verifier may adaptively read both public primitives after receiving the bytes. -/
abbrev VerifierReads := RawSHA + (ByteArray →ₒ Prefix128)

def evalVerifierReads {A : Type} (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) : A := simulateQ (r := Id) (fun
      | .inl k => pure (table k)
      | .inr k => pure (shake k)) P

def runVerifierReads {A : Type} (shake : ByteArray → Prefix128) (P : OracleComp VerifierReads A) : OracleComp Raw A :=
  simulateQ (fun
    | .inl k => raw k
    | .inr k => pure (shake k)) P

/-- Evaluating a read-only verifier against fixed public replies returns its deterministic result. -/
theorem runVerifierReads_fixed {A : Type} (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) :
    simulateQ (Signing.Table.fixed table) (runVerifierReads shake P) = pure (evalVerifierReads table shake P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    cases t with
    | inl k =>
      simpa [runVerifierReads,evalVerifierReads,raw,Signing.Table.fixed,simulateQ_bind,simulateQ_spec_query]
        using ih (table k)
    | inr k =>
      simpa [runVerifierReads,evalVerifierReads,simulateQ_bind,simulateQ_spec_query] using ih (shake k)

open Classical in
noncomputable def sourceUnsigned (log : SigningLog) (answer : Option ByteArray) : Bool :=
  answer.any (fun m => decide (Signing.MessageFresh log m))

private theorem sourceUnsigned_iff (log : SigningLog) (a : Option ByteArray) :
    sourceUnsigned log a = true ↔ ∃ m, a = some m ∧ Signing.MessageFresh log m := by
  classical
  cases a <;> simp [sourceUnsigned]

/-- Run only the original wallet, its randomized signer, and the proposed source verifier.
On refusal there is no target. A successful verifier returns the exact target message.
The game checks that message against the original signing log after verification. -/
noncomputable def originalReadVerifier {Out : Type} (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (wallet : OracleComp Client Out) (log : SigningLog) (read : Out → OracleComp VerifierReads (Option ByteArray)) :
    OracleComp Raw Bool := do
  let x ← liftComp ($ᵗ Sample) Raw
  let shake := joinedShake outsideShake x.1
  let result ← lowerRaw (compileMarked secret shake (originalClient wallet) log)
  let answer ← runVerifierReads shake (read result.1.1)
  pure (sourceUnsigned result.1.2 answer)

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- A source verifier's successful read passes the selected score under the same fixed SHA table. -/
theorem originalReadVerifier_le_score_fixed (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (pv : ParsedBindingTail pg v)
    (wallet : OracleComp Client Out) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (log : SigningLog)
    (read : Out → OracleComp VerifierReads (Option ByteArray)) (selected : Obs × SigningLog → Bool)
    (table : ByteArray → BindingDigest)
    (hincl : ∀ sh o l m, evalVerifierReads table sh (read o) = some m → Signing.MessageFresh l m →
      selected (fixedObservation (profile := profile) pg v table sh pv o,l) = true) :
    adv (simulateQ (Signing.Table.fixed table) (originalReadVerifier secret outsideShake wallet log read)) ≤
    adv (simulateQ (Signing.Table.fixed table) (originalRawScore (profile := profile) pg v secret outsideShake
      pv wallet log selected)) := by
  simp only [adv,originalReadVerifier,originalRawScore,simulateQ_bind,Signing.simulateQ_fixed_liftCoins,
    compileFixed,simulateQ_pure,runVerifierReads_fixed,pure_bind]
  apply prEvent_bind_mono_of_forall_le
  intro x
  let sh := joinedShake outsideShake x.1
  let f := fixedObservation (profile := profile) pg v table sh pv
  have law := fixedOriginalMap table sh wallet (observePublicPass (profile := profile) pg v pv wallet)
    f (observedPass_fixed (profile := profile) pg v table sh pv wallet)
  simp only [sh] at law
  rw [law]
  simp only [simulateQ_map,StateT.run_map,bind_map_left,attachLog]
  apply prEvent_bind_mono_of_forall_le
  intro z
  let a := evalVerifierReads table sh (read z.1.1)
  by_cases ok : sourceUnsigned z.1.2 a = true
  · obtain ⟨msg,accepted,fresh⟩ := (sourceUnsigned_iff _ _).mp ok
    have target : selected (f z.1.1,z.1.2) = true := hincl sh z.1.1 z.1.2 msg accepted fresh
    change Pr{let b ← pure (sourceUnsigned z.1.2 a)}[b = true] ≤ Pr{let b ← pure (selected (f z.1.1,z.1.2))}[b = true]
    simp [ok,target]
  · have off : sourceUnsigned z.1.2 a = false := Bool.eq_false_iff.mpr ok
    change Pr{let b ← pure (sourceUnsigned z.1.2 a)}[b = true] ≤ _
    simp [off]

variable [SampleableType Nonce]

/-- The source verifier receives only the public issuer key, request nonce and actual wallet
output. Its post-wallet public reads use the same SHA and SHAKE answers as the wallet and signer. -/
noncomputable def enrolledReadVerifier (I : Issuer BLSScalar G1 L)
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) : OracleComp Raw Bool := do
  let Q := secret • p256Generator
  let k ← liftComp I.keyGen Raw
  let z ← liftComp (preNonceDraw I k Q signedIndex issuedLimbs pre (Nonce := Nonce)) Raw
  originalReadVerifier secret outsideShake (wallet z.1.1 z.2 Q) log (read (I.pk k) z.2)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Additional read-only checks in the complete source verifier may inspect different public
addresses. Only the implication on accepted source executions is required. -/
theorem enrolledReadVerifier_le_selected (v : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (pv : ∀ n, ParsedBindingTail pg (v n)) (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : I.K → Nonce → Obs × SigningLog → Bool)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat) (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog)
    (hincl : ∀ k n table sh o l m, evalVerifierReads table sh (read (I.pk k) n o) = some m →
      Signing.MessageFresh l m →
      selected k n (fixedObservation (profile := profile) pg (v n) table sh (pv n) o,l) = true) :
    let source := enrolledReadVerifier I read secret outsideShake signedIndex issuedLimbs pre wallet log
    let model := enrolledScoreProgram (profile := profile) pg v pv selected secret outsideShake
      signedIndex issuedLimbs pre wallet log
    adv (Prod.fst <$> runPublic source (fun _ => none)) ≤ adv (Prod.fst <$> runPublic model (fun _ => none)) := by
  intro source model
  apply lazy_adv_mono_of_fixed
  intro table
  simp only [adv,source,model,enrolledReadVerifier,enrolledScoreProgram,simulateQ_bind,Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  exact originalReadVerifier_le_score_fixed (profile := profile) pg (v z.2) (pv z.2) _ secret outsideShake log _ _ table
    (hincl k z.2 table)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

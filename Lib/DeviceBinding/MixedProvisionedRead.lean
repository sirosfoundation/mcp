-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ExteriorShakeAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd
open CanonicalFourSlot Socket
open Signing.ReplayAuxiliary (embed resolve resolve_embed)

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Keep public SHA-256 and public SHAKE on separate byte-indexed ports. -/
abbrev MixedPublicReads := Raw + ShakePort

private noncomputable def mixedWalletStep (secret : P256Scalar) :
    QueryImpl Client (StateT SigningLog (OracleComp MixedPublicReads))
  | .inl t => fun log => embed
      ((Signing.DigestReplay.impl p256XModOrder p256Generator InnerDigestSigning.p256Representative secret t).run log)
  | .inr (.inl (.inl key)) => StateT.lift (MixedPublicReads.query (.inl (.inr key)))
  | .inr (.inl (.inr (dst, text))) => StateT.lift (embed (bbsScalarView <$> nativeExpand text dst))
  | .inr (.inr key) => StateT.lift (MixedPublicReads.query (.inr key))

private noncomputable def mixedWallet {A : Type} (secret : P256Scalar) (P : OracleComp Client A)
    (log : SigningLog) : OracleComp MixedPublicReads (A × SigningLog) :=
  (simulateQ (mixedWalletStep secret) P).run log

/-- Fixing the SHAKE port leaves the existing public-SHA-only execution. -/
def fixedMixedShake {A : Type} (shake : ByteArray → Prefix128) (P : OracleComp MixedPublicReads A) : OracleComp Raw A :=
  simulateQ (resolve shake) P

private theorem mixedWalletStep_fixed (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (t : Client.Domain) (log : SigningLog) :
    fixedMixedShake shake ((mixedWalletStep secret t).run log) =
      lowerRaw (compileMarked secret shake (Client.query t) log) := by
  rcases t with t | ((key | ⟨dst, text⟩) | key)
  · have physical : compileMarked secret shake (Client.query (.inl t)) log =
        embed (Aux := ScalarPort) ((Signing.DigestReplay.impl p256XModOrder p256Generator
          InnerDigestSigning.p256Representative secret t).run log) := by
      rw [compileMarked, simulateQ_spec_query]
      rfl
    rw [physical, lowerRaw_embed]
    exact resolve_embed shake _
  · change fixedMixedShake shake ((mixedWalletStep secret (.inr (.inl (.inl key)))).run log) =
      lowerRaw (compileMarked secret shake (SharedShaReplay.sha key) log)
    simp only [mixedWalletStep, StateT.run_lift, fixedMixedShake, simulateQ_map, simulateQ_spec_query,
      resolve, compile_sha, lowerRaw, bind_pure_comp]
    rfl
  · change fixedMixedShake shake ((mixedWalletStep secret (.inr (.inl (.inr (dst,text))))).run log) =
      lowerRaw (compileMarked secret shake (scalar (dst,text)) log)
    simp only [mixedWalletStep, StateT.run_lift, fixedMixedShake, simulateQ_map, resolve_embed,
      compile_scalar, lowerRaw, simulateQ_spec_query, bind_pure_comp]
    rfl
  · rfl

private theorem mixedWallet_fixed {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog) :
    fixedMixedShake shake (mixedWallet secret P log) = lowerRaw (compileMarked secret shake P log) := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [mixedWallet, fixedMixedShake, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      compileMarked_bind, lowerRaw_bind]
    change (fixedMixedShake shake ((mixedWalletStep secret t).run log) >>= fun z =>
      fixedMixedShake shake (mixedWallet secret (next z.1) z.2)) = _
    simp only [mixedWalletStep_fixed, ih]

private def mixedVerifierReads {A : Type} (P : OracleComp VerifierReads A) : OracleComp MixedPublicReads A :=
  simulateQ (fun
    | .inl key => MixedPublicReads.query (.inl (.inr key))
    | .inr key => MixedPublicReads.query (.inr key)) P

private theorem mixedVerifierReads_fixed {A : Type} (shake : ByteArray → Prefix128)
    (P : OracleComp VerifierReads A) :
    fixedMixedShake shake (mixedVerifierReads P) = runVerifierReads shake P := by
  induction P using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t next ih =>
    simp only [fixedMixedShake, mixedVerifierReads, runVerifierReads, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    cases t with
    | inl k => simp only [resolve, raw, simulateQ_spec_query, ih]
    | inr k => simp only [resolve, simulateQ_spec_query, pure_bind, ih]

/-- The original wallet, device signer and verifier on distinct public SHA and SHAKE ports. -/
noncomputable def mixedOriginalRead {Out : Type} (secret : P256Scalar) (wallet : OracleComp Client Out)
    (log : SigningLog) (read : Out → OracleComp VerifierReads (Option ByteArray)) : OracleComp MixedPublicReads Bool := do
  let result ← mixedWallet secret (originalClient wallet) log
  let answer ← mixedVerifierReads (read result.1.1)
  pure (sourceUnsigned result.1.2 answer)

theorem mixedOriginalRead_fixed {Out : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (wallet : OracleComp Client Out) (log : SigningLog) (read : Out → OracleComp VerifierReads (Option ByteArray)) :
    fixedMixedShake shake (mixedOriginalRead secret wallet log read) = (do
      let result ← lowerRaw (compileMarked secret shake (originalClient wallet) log)
      let answer ← runVerifierReads shake (read result.1.1)
      pure (sourceUnsigned result.1.2 answer)) := by
  unfold mixedOriginalRead
  simp only [fixedMixedShake, simulateQ_bind, simulateQ_pure]
  change (fixedMixedShake shake (mixedWallet secret (originalClient wallet) log) >>= fun z =>
    fixedMixedShake shake (mixedVerifierReads (read z.1.1)) >>= fun a => pure (sourceUnsigned z.1.2 a)) = _
  simp only [mixedWallet_fixed, mixedVerifierReads_fixed]

variable {G1 Out State Nonce : Type} {limbs L : Nat} {cfg : TransferConfig}
variable [SampleableType Nonce]

private structure MixedReadState (issuers : Nat → Issuer BLSScalar G1 L) (State Nonce : Type) where
  secret : EnrollmentSecret
  domain : Nat
  pk : (issuers domain).PK
  state : State
  nonce : Nonce

private noncomputable def mixedReadPrelude
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State) :
    OracleComp Raw (MixedReadState issuers State Nonce) := do
  let d ← liftComp (Signing.sampleSigningKey P256Scalar) Raw
  provisionIssuer payload fun a => do
    let k ← liftComp (issuers a).keyGen Raw
    let z ← liftComp (preNonceDraw (issuers a) k (d.val • p256Generator) signedIndex
      (signingKeyEnrollment cfg.bx width d).issuedLimbs (pre a) (Nonce := Nonce)) Raw
    pure ⟨d,a,(issuers a).pk k,z.1.1,z.2⟩

/-- The actual one-pass enrolled byte experiment with both public primitives
left open. The issuer domain uses SHA before issuance. The original signer and
post-wallet verification then use the same public ports as the wallet. -/
noncomputable def mixedRandomProvisionedRead
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) : OracleComp MixedPublicReads Bool := do
  let z ← embed (mixedReadPrelude payload issuers width signedIndex pre (Nonce := Nonce))
  mixedOriginalRead z.secret.val (wallet z.state z.nonce (z.secret.val • p256Generator)) []
    (read z.domain z.pk z.nonce)

/-- In the original byte experiment the replacement word is unused. The
registered SHAKE prefix can be drawn first, independently of issuer setup,
without changing the original returned bit. -/
theorem randomProvisionedRead_mixed_law
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (outside : ByteArray → Prefix128) (cache : Cache) :
    (Prod.fst <$> runPublic (randomProvisionedRead payload issuers read width outside signedIndex pre wallet) cache) =ᵈ
      (($ᵗ DigestWords) >>= fun words => Prod.fst <$> runPublic
        (fixedMixedShake (joinedShake outside words) (mixedRandomProvisionedRead payload issuers read width signedIndex pre wallet)) cache) := by
  let prepare := mixedReadPrelude payload issuers width signedIndex pre (Nonce := Nonce)
  let after := fun z : MixedReadState issuers State Nonce =>
    mixedOriginalRead z.secret.val (wallet z.state z.nonce (z.secret.val • p256Generator)) [] (read z.domain z.pk z.nonce)
  let run := fun (words : DigestWords) z => fixedMixedShake (joinedShake outside words) (after z)
  have old : randomProvisionedRead payload issuers read width outside signedIndex pre wallet =
      (prepare >>= fun z => liftComp ($ᵗ Sample) Raw >>= fun s => run s.1 z) := by
    simp only [randomProvisionedRead, prepare, mixedReadPrelude, provisionIssuer, enrolledReadVerifier,
      originalReadVerifier, run, after, mixedOriginalRead_fixed, bind_assoc, pure_bind]
  have fixed (words : DigestWords) : fixedMixedShake (joinedShake outside words)
      (mixedRandomProvisionedRead payload issuers read width signedIndex pre wallet) = (prepare >>= run words) := by
    unfold mixedRandomProvisionedRead
    simp only [fixedMixedShake, simulateQ_bind, resolve_embed]
    rfl
  have runBind {A B : Type} (P : OracleComp Raw A) (next : A → OracleComp Raw B) (c : Cache) :
      runPublic (P >>= next) c = runPublic P c >>= fun z => runPublic (next z.1) z.2 := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  have runPrepared (next : MixedReadState issuers State Nonce → OracleComp Raw Bool) :
      Prod.fst <$> runPublic (prepare >>= next) cache =
        (runPublic prepare cache >>= fun z => Prod.fst <$> runPublic (next z.1) z.2) := by
    rw [runBind, map_bind]
  rw [old, runPrepared]
  simp only [runPublic_independent_prelude, fixed, runPrepared]
  let trial := fun (z : MixedReadState issuers State Nonce × Cache) (s : Sample) => Prod.fst <$> runPublic (run s.1 z.1) z.2
  refine (OracleComp.EvalDistEq.bind_bind_swap (runPublic prepare cache) ($ᵗ Sample) trial).trans ?_
  have split : ($ᵗ Sample : ProbComp Sample) =
      (do let words ← $ᵗ DigestWords; let fresh ← $ᵗ Prefix128; pure (words, fresh)) :=
    SampleableType.uniformSample_prod_eq_bind DigestWords Prefix128
  rw [split]
  simp only [bind_assoc, pure_bind, trial]
  apply _root_.EvalDistEq.bind_right
  intro words
  exact OracleComp.EvalDistEq.bind_const _ _

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

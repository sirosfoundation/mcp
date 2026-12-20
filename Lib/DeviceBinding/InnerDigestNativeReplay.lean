-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNativeOpen
import DeviceBinding.InnerDigestNativeChecks
import DeviceBinding.ReplayAuxiliaryTapeSchedule
import DeviceBinding.SigningDigestAccess

/-! # The real bounded native extraction reads the digest table lazily -/

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec Star Socket Signing
open Signing.ReplayAuxiliary InnerDigestNative

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 3000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1) (GT HT : Tom)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "Candidate" => (Output × Signing.Log P256Scalar ByteArray)
local notation "Scene(" h ")" => setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates h pg GT HT v.ok
local notation "Slots" => fourSlot profile limbs cfg.reps cfg.bc
local notation "Physical" => Signing.SigningSpec P256Scalar ByteArray
local notation "Retained" => Option (Candidate × ReplayProofAt v.codec v.scalar profile)

private def rawHash (d : BindingDigest) : ByteArray → P256Scalar := fun _ => InnerDigestSigning.p256Representative d
private def fixedHash (digests : ByteArray → BindingDigest) : ByteArray → P256Scalar :=
  InnerDigestSigning.p256Representative ∘ digests

private noncomputable def openAcc (q : Nat) (c : Fin (q + 4) → Answer) (r : RunOut 4 q Candidate) :
    OracleComp (OpenSchedule (Fin (q + 4) → Answer) (RunOut 4 q Candidate) DigestPort) Bool := do
  let digest ← (OpenSchedule (Fin (q + 4) → Answer) (RunOut 4 q Candidate) DigestPort).query
    (.inr (v.device.statement r.out.1.1).val)
  pure (accRun (loggedSetting Scene(rawHash digest)) c r)

private noncomputable def openVer (q : Nat) (i : Fin 4) (r : RunOut 4 q Candidate) (x : Answer) :
    OracleComp (OpenSchedule (Fin (q + 4) → Answer) (RunOut 4 q Candidate) DigestPort) Bool := do
  let digest ← (OpenSchedule (Fin (q + 4) → Answer) (RunOut 4 q Candidate) DigestPort).query
    (.inr (v.device.statement r.out.1.1).val)
  pure (verRun (loggedSetting Scene(rawHash digest)) i r x)

private theorem openAcc_fixed (digests : ByteArray → BindingDigest)
    (q : Nat) (c : Fin (q + 4) → Answer) (r : RunOut 4 q Candidate) :
    simulateQ (resolve (Aux := DigestPort) digests) (openAcc (profile := profile) pg GT HT v q c r) =
      pure (accRun (loggedSetting Scene(fixedHash digests)) c r) := by
  simp only [openAcc, simulateQ_bind, simulateQ_spec_query, resolve, pure_bind, simulateQ_pure]
  exact congrArg pure (accRun_congr_message_hash p256_order_annihilates pg GT HT
    (rawHash (digests (v.device.statement r.out.1.1).val)) (fixedHash digests) v.device v.scalar v.ok c r rfl)

private theorem openVer_fixed (digests : ByteArray → BindingDigest)
    (q : Nat) (i : Fin 4) (r : RunOut 4 q Candidate) (x : Answer) :
    simulateQ (resolve (Aux := DigestPort) digests) (openVer (profile := profile) pg GT HT v q i r x) =
      pure (verRun (loggedSetting Scene(fixedHash digests)) i r x) := by
  simp only [openVer, simulateQ_bind, simulateQ_spec_query, resolve, pure_bind, simulateQ_pure]
  exact congrArg pure (verRun_congr_message_hash p256_order_annihilates pg GT HT
    (rawHash (digests (v.device.statement r.out.1.1).val)) (fixedHash digests) v.device v.scalar v.ok i r x rfl)

private noncomputable def openRest (q : Nat) :=
  firstAcceptingOpen (loggedSetting Scene(rawHash 0)) Slots q
    (openAcc (profile := profile) pg GT HT v q) (openVer (profile := profile) pg GT HT v q)

private theorem openRest_fixed (digests : ByteArray → BindingDigest)
    (q : Nat) (c : Fin (q + 4) → Answer) (r : RunOut 4 q Candidate) :
    simulateQ (resolve (Aux := DigestPort) digests) (openRest (profile := profile) pg GT HT v q c r) =
      firstAcceptingAfterBase (loggedSetting Scene(fixedHash digests)) Slots q c r := by
  apply firstAcceptingOpen_fixed
  · exact openAcc_fixed (profile := profile) pg GT HT v digests q
  · exact openVer_fixed (profile := profile) pg GT HT v digests q
  · rfl

private noncomputable def openRecovery (result : Retained) :
    OracleComp (Physical + DigestPort) (Option (Signature P256Scalar)) := do
  match result with
  | none => pure none
  | some (o, proofs) =>
    let digest ← (Physical + DigestPort).query (.inr (v.device.statement o.1.1).val)
    pure (authenticationRecover (profile := profile) v.device v.scalar (rawHash digest) pg GT HT
      v.ok v.core v.plugins o.1 proofs)

private theorem openRecovery_fixed (digests : ByteArray → BindingDigest) (result : Retained) :
    simulateQ (resolve (Aux := DigestPort) digests) (openRecovery (profile := profile) pg GT HT v result) =
      pure (result.bind fun (o, proofs) => authenticationRecover (profile := profile) v.device v.scalar
        (fixedHash digests) pg GT HT v.ok v.core v.plugins o.1 proofs) := by
  cases result with
  | none => rfl
  | some result =>
    obtain ⟨o, proofs⟩ := result
    simp only [openRecovery, simulateQ_bind, simulateQ_spec_query, resolve, pure_bind, simulateQ_pure,
      Option.bind, authenticationRecover, presentationRecover]
    rw [selectedDeviceResult_congr_message_hash p256_order_annihilates pg GT HT
      (rawHash (digests (v.device.statement o.1.1).val)) (fixedHash digests) v.device v.scalar v.ok
      v.core v.plugins o.1 proofs rfl]

private theorem posTail_fixed_hash (f g : ByteArray → P256Scalar)
    (q : Nat) (c : Fin (q + 4) → Answer) (o : Candidate) (st : Signing.PosState Key Answer) :
    Signing.posTail (loggedSetting Scene(f)) q c o st = Signing.posTail (loggedSetting Scene(g)) q c o st := by
  have he : (loggedSetting (Log := Signing.Log P256Scalar ByteArray) Scene(f)).hashOf =
      (loggedSetting (Log := Signing.Log P256Scalar ByteArray) Scene(g)).hashOf := by
    funext i z
    simp only [loggedSetting_hashOf, setting_hashOf]
  unfold Signing.posTail Star.runOut
  rw [he]

private noncomputable def openPass (valid : cfg.Valid)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (q : Nat)
    (Q : P256Point) (c : Fin (q + 4) → Answer) (memo : SigningTapeMemo P256Scalar ByteArray) :=
  ReplayAuxiliary.signedStarPass Scene(rawHash 0)
    (decorateOpen (keys v.codec v.scalar v.device) (restoreOpen (profile := profile) valid (P Q))) q c memo

private theorem openPass_fixed (valid : cfg.Valid) (digests : ByteArray → BindingDigest)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (q : Nat)
    (Q : P256Point) (c : Fin (q + 4) → Answer) (memo : SigningTapeMemo P256Scalar ByteArray) :
    simulateQ (resolve (Aux := DigestPort) digests) (openPass (profile := profile) pg GT HT v valid P q Q c memo) =
      Signing.signedStarPass Scene(fixedHash digests)
        (fun Q => Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
          (restoreSeparateDeviceProver (profile := profile) valid (fun Q => forward digests (P Q)) Q)) q Q c memo := by
  simp only [openPass, ReplayAuxiliary.signedStarPass_fixed, decorateOpen_fixed, restoreOpen_fixed]
  simp only [Signing.signedStarPass, Signing.signedPosRun, Signing.signedPosProgram, posTail_fixed_hash (profile := profile) pg GT HT v
    (rawHash 0) (fixedHash digests)]

/-- The actual capped canonical reduction, with digest reads during the raw
callback, left open during scheduling, verification and signature recovery. -/
noncomputable def nativeSigningAdversaryOpen (valid : cfg.Valid)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (q T : Nat)
    (fallback : ByteArray) (Q : P256Point) : OracleComp (Physical + DigestPort) (ByteArray × Signature P256Scalar) := do
  let pass := openPass (profile := profile) pg GT HT v valid P (q + 4)
  let (target, st) ← openOriginal (fun Q => embed (Signing.initSigningTape Q))
    (embed (liftComp ($ᵗ (Fin (q + 4 + 4) → Answer)) Physical)) pass
    (fun _ r => authenticationTarget (profile := profile) v.device r.out.1)
    (openRest (profile := profile) pg GT HT v (q + 4)) Q
  let signature ← openCapped (pass Q) (openRecovery (profile := profile) pg GT HT v) T st
  pure (lateSignatureOutput fallback target signature)

/-- Resolving the shared digest recovers the exact bounded native signing
adversary, including all arguments and ordering of the retained signing calls. -/
theorem nativeSigningAdversaryOpen_fixed (valid : cfg.Valid) (digests : ByteArray → BindingDigest)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (q T : Nat)
    (fallback : ByteArray) (Q : P256Point) :
    simulateQ (resolve (Aux := DigestPort) digests)
      (nativeSigningAdversaryOpen (profile := profile) pg GT HT v valid P q T fallback Q) =
      authenticationSigningAdversary (profile := profile) v.device v.scalar (fixedHash digests) pg GT HT v.ok v.core v.plugins
        (fun Q => Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
          (restoreSeparateDeviceProver (profile := profile) valid (fun Q => forward digests (P Q)) Q)) (q + 4) T fallback Q := by
  unfold nativeSigningAdversaryOpen authenticationSigningAdversary lateForgeryReduction
  simp only [firstAcceptingLiveSigningClient, firstAcceptingSigningClient, simulateQ_bind, simulateQ_pure]
  have he := openOriginal_fixed digests (fun Q => embed (Signing.initSigningTape Q))
    (embed (liftComp ($ᵗ (Fin (q + 4 + 4) → Answer)) Physical))
    (openPass (profile := profile) pg GT HT v valid P (q + 4))
    (fun _ r => authenticationTarget (profile := profile) v.device r.out.1)
    (openRest (profile := profile) pg GT HT v (q + 4)) Q
  simp only [resolve_embed, openPass_fixed, openRest_fixed] at he
  have hSlots : (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates
      (fixedHash digests) pg GT HT v.ok v.core v.plugins).slot = Slots := rfl
  rw [hSlots, ← he, bind_map_left]
  refine bind_congr fun z => ?_
  rw [openCapped_fixed _ _ _ _ (openRecovery_fixed (profile := profile) pg GT HT v digests)]
  simp only [projectOriginal, openPass_fixed]
  rfl

open Classical in
/-- The selected candidate is checked after the real bounded callbacks, using
one physical signing log and one lazy digest port for the whole experiment. -/
noncomputable def nativeStrongOpen (valid : cfg.Valid)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (secret : P256Scalar)
    (q T : Nat) (fallback : ByteArray) : OracleComp (Signing.Table.Spec ByteArray BindingDigest) Bool := do
  let Q := secret • p256Generator
  let (candidate, log) ← (simulateQ
    (DigestReplay.accessImpl p256XModOrder p256Generator InnerDigestSigning.p256Representative secret)
    (DigestReplay.fromOpen (nativeSigningAdversaryOpen (profile := profile) pg GT HT v valid P q T fallback Q))).run []
  let digest ← (Signing.Table.Spec ByteArray BindingDigest).query (.inr candidate.1)
  pure (decide (StrongWin p256XModOrder p256Generator Q (rawHash digest) log candidate.1 candidate.2))

/-- The pointwise strong-forgery outcome is exactly the existing native trial
once the one digest table is fixed, including failures and fallback. -/
theorem nativeStrongOpen_fixed (valid : cfg.Valid) (digests : ByteArray → BindingDigest)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (secret : P256Scalar)
    (q T : Nat) (fallback : ByteArray) :
    simulateQ (Signing.Table.fixed digests) (nativeStrongOpen (profile := profile) pg GT HT v valid P secret q T fallback) =
      preNonceNativeStrong (profile := profile) pg (fixedHash digests) GT HT v
        (restoreSeparateDeviceProver (profile := profile) valid (fun Q => forward digests (P Q))) secret q T fallback := by
  unfold nativeStrongOpen preNonceNativeStrong
  simp only [simulateQ_bind, DigestReplay.access_fixed, DigestReplay.fromOpen_fixed, nativeSigningAdversaryOpen_fixed,
    simulateQ_spec_query, Signing.Table.fixed, pure_bind, simulateQ_pure]
  rw [map_eq_bind_pure_comp]
  rfl

local notation "Addressed" => Table.ReplySpec P256Scalar ByteArray

private noncomputable def openExtract (valid : cfg.Valid)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (q : Nat) (Q : P256Point) :
    OracleComp (Addressed + DigestPort) (Retained × Nat) := tapeCountOpen
  (fun c => ReplayAuxiliary.signedPosRun Scene(rawHash 0)
    (decorateOpen (keys v.codec v.scalar v.device) (restoreOpen (profile := profile) valid (P Q))) q c)
  (do
    let c ← embed (liftComp ($ᵗ (Fin (q + 4) → Answer)) (LookupSpec (q + 4) Answer (RunOut 4 q Candidate)))
    let original ← embed (look c)
    openRest (profile := profile) pg GT HT v q c original)

private theorem openExtract_fixed (valid : cfg.Valid) (digests : ByteArray → BindingDigest)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (q : Nat) (Q : P256Point) :
    simulateQ (resolve (Aux := DigestPort) digests) (openExtract (profile := profile) pg GT HT v valid P q Q) =
      Signing.signingExtract Scene(fixedHash digests) Slots
        (Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
          (restoreSeparateDeviceProver (profile := profile) valid (fun Q => forward digests (P Q)) Q)) q := by
  simp only [openExtract, tapeCountOpen_fixed, ReplayAuxiliary.signedPosRun_fixed, decorateOpen_fixed, restoreOpen_fixed,
    simulateQ_bind, resolve_embed, openRest_fixed, Signing.signingExtract]
  rw [firstAccepting_alg_split]
  simp only [Signing.signedPosRun, Signing.signedPosProgram, posTail_fixed_hash (profile := profile) pg GT HT v
    (rawHash 0) (fixedHash digests)]
  rfl

private theorem authenticationBad_hash (f g : ByteArray → P256Scalar) (k : I.K)
    (issued : List (PresentationIssuance L)) (o : Output) (π₂ : ReplayProofAt v.codec v.scalar profile)
    (h : f (v.device.statement o.1).val = g (v.device.statement o.1).val) :
    AuthenticationBad (profile := profile) v.device v.scalar f pg GT HT v.ok v.core v.plugins k issued o π₂ ↔
      AuthenticationBad (profile := profile) v.device v.scalar g pg GT HT v.ok v.core v.plugins k issued o π₂ := by
  unfold AuthenticationBad selectedSigningBreak
  rw [selectedDeviceResult_congr_message_hash p256_order_annihilates pg GT HT f g v.device v.scalar v.ok
    v.core v.plugins o π₂ h]
  rfl

open Classical in
private noncomputable def openBreakProgram (valid : cfg.Valid)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (Q : P256Point)
    (k : I.K) (issued : List (PresentationIssuance L)) (q : Nat) : OracleComp (Addressed + DigestPort) Bool := do
  let (result, _) ← openExtract (profile := profile) pg GT HT v valid P (q + 4) Q
  match result with
  | none => pure false
  | some (o, proofs) =>
    let digest ← (Addressed + DigestPort).query (.inr (v.device.statement o.1.1).val)
    pure (decide (AuthenticationBad (profile := profile) v.device v.scalar (rawHash digest)
      pg GT HT v.ok v.core v.plugins k issued o.1 proofs))

open Classical in
private theorem openBreakProgram_fixed (valid : cfg.Valid) (digests : ByteArray → BindingDigest)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (Q : P256Point)
    (k : I.K) (issued : List (PresentationIssuance L)) (q : Nat) :
    simulateQ (resolve (Aux := DigestPort) digests) (openBreakProgram (profile := profile) pg GT HT v valid P Q k issued q) =
      (fun z => decide (Signing.pairBreak
        (AuthenticationBad (profile := profile) v.device v.scalar (fixedHash digests) pg GT HT v.ok v.core v.plugins k issued) z.1)) <$>
        Signing.signingExtract Scene(fixedHash digests) Slots
          (Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
            (restoreSeparateDeviceProver (profile := profile) valid (fun Q => forward digests (P Q)) Q)) (q + 4) := by
  unfold openBreakProgram
  simp only [simulateQ_bind, openExtract_fixed, map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨result, n⟩
  rcases result with none | ⟨o, proofs⟩
  · simp [Signing.pairBreak]
  · simp only [simulateQ_bind, simulateQ_spec_query, resolve, pure_bind, simulateQ_pure, Function.comp_apply,
      Signing.pairBreak, Option.some.injEq, Prod.mk.injEq]
    have he := authenticationBad_hash (profile := profile) pg GT HT v
      (rawHash (digests (v.device.statement o.1.1).val)) (fixedHash digests) k issued o.1 proofs rfl
    by_cases h : AuthenticationBad (profile := profile) v.device v.scalar (fixedHash digests) pg GT HT
        v.ok v.core v.plugins k issued o.1 proofs
    · simp [h, he.mpr h]
    · simp [h, mt he.mp h]

/-- The actual native named-break experiment, including all complete callbacks
and the original issuance log, reads from the one lazy digest port. -/
noncomputable def nativeBreakOpen (valid : cfg.Valid)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (secret : P256Scalar)
    (k : I.K) (issued : List (PresentationIssuance L)) (q : Nat) : OracleComp (Signing.Table.Spec ByteArray BindingDigest) Bool :=
  let p := (simulateQ (relay Signing.Table.forward)
    (openBreakProgram (profile := profile) pg GT HT v valid P (secret • p256Generator) k issued q)).run (fun _ => none)
  (fun z => z.1.1) <$> (simulateQ
    (DigestReplay.accessImpl p256XModOrder p256Generator InnerDigestSigning.p256Representative secret)
    (DigestReplay.fromOpen p)).run []

/-- No qualitative change is made to the named break when the shared digest
table is fixed. The same replay count, issued context and signing cache apply. -/
theorem nativeBreakOpen_fixed (valid : cfg.Valid) (digests : ByteArray → BindingDigest)
    (P : P256Point → OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (secret : P256Scalar)
    (k : I.K) (issued : List (PresentationIssuance L)) (q : Nat) :
    simulateQ (Signing.Table.fixed digests) (nativeBreakOpen (profile := profile) pg GT HT v valid P secret k issued q) =
      preNonceNativeBreak (profile := profile) pg (fixedHash digests) GT HT v
        (restoreSeparateDeviceProver (profile := profile) valid (fun Q => forward digests (P Q))) secret k issued q := by
  have hs : (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates (fixedHash digests) pg GT HT
    v.ok v.core v.plugins).slot = Slots := rfl
  unfold nativeBreakOpen preNonceNativeBreak Signing.deviceRun Signing.Table.live
  simp only [simulateQ_map, DigestReplay.access_fixed, DigestReplay.fromOpen_fixed, relay_fixed, openBreakProgram_fixed,
    StateT.run_map, Functor.map_map, hs]
  rfl

end DeviceBinding.CanonicalFourSlot

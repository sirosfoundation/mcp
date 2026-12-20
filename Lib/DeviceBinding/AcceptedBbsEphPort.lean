-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedBbsPort

namespace DeviceBinding.AcceptedTranscript

open Socket Star CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- The selected issuer's configured BBS and EPH parameters for one request. -/
structure BbsEphRequest (limbs coreCount L : Nat) where
  transfer : TransferConfig
  layout : RegisteredRequest limbs coreCount L
  nonce : ByteArray
  scope : PresentationScope L
  disclosures : DisclosureScalarMap L
  generators : SigGens BlsG1 L
  pedersen : PedGens BlsG1
  hashToScalar : BbsHashToScalar
  issuer : BlsG2
  width : L ≤ 128

variable {limbs coreCount L : Nat}

/-- The BBS statement and EPH proof both come from these original wire bytes.
    The EPH signing preimage is retained on the output itself. -/
structure BbsEphOutput (r : BbsEphRequest limbs coreCount L) where
  envelope : Octets
  presentation : ByteArray
  retained : RetainedPresentationEPH r.transfer r.layout r.nonce r.scope r.disclosures envelope presentation
  bbs : BbsVerifierInput
  wireRead : retainPresentationEPH r.transfer r.layout r.nonce r.scope r.disclosures envelope presentation = some retained
  bbsRead : readBbsVerifierInput retained r.generators r.pedersen r.hashToScalar = some bbs
  issuer : bbs.issuer = r.issuer

/-- Read the original wire, prepare the native BBS proof and select its
    independently configured issuer before building the verifier output. -/
def readBbsEphOutput (r : BbsEphRequest limbs coreCount L) (envelope : Octets) (presentation : ByteArray) :
    Option (BbsEphOutput r) :=
  match h : retainPresentationEPH r.transfer r.layout r.nonce r.scope r.disclosures envelope presentation with
  | none => none
  | some retained =>
    match hs : readBbsVerifierInput retained r.generators r.pedersen r.hashToScalar with
    | none => none
    | some bbs => if hi : bbs.issuer = r.issuer then some ⟨envelope, presentation, retained, bbs, h, hs, hi⟩ else none

/-- Compose the actual byte read from the selected wire, prepared BBS input,
    and checked issuer equality retained on the same output. -/
theorem BbsEphOutput.read {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) :
    readBbsEphOutput r o.envelope o.presentation = some o := by
  unfold readBbsEphOutput
  split
  next hNone => rw [o.wireRead] at hNone; cases hNone
  next retained hRead =>
    have hRetained := Option.some.inj (hRead.symm.trans o.wireRead)
    subst retained
    split
    next hNone => rw [o.bbsRead] at hNone; cases hNone
    next bbs hPrepared =>
      have hBbs := Option.some.inj (hPrepared.symm.trans o.bbsRead)
      subst bbs
      split
      next hIssuer => cases o; rfl
      next hIssuer => exact (hIssuer o.issuer).elim

/-- The selected original credential's independently configured issuer
    bytes decode to the issuer point retained by the EPH proof. -/
theorem RetainedPresentationEPH.read_scopeIssuer {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (retained : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input) :
    readBlsIssuerKey (bytes scope.issuerKey) = some retained.retained.2.issuer := by
  obtain ⟨parsed, hp, hd⟩ := retainedStatement request nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) retained.retained.2.statement
  have hEnv := (retainConcreteAnnexEnvelope_original retained.retentionRead).2.1
  have hEnvFields : parsed.fields.env = envelope := by
    change octets (DeviceCanonicalCodecs.Stmt.decoded
      (codec request nonce (readBlsG1 true) readTomCompressed
        (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed)) retained.retained.2.statement).env =
      envelope at hEnv
    simpa [hd, ParsedMessage.deviceMessage, bytes, octets] using hEnv
  have hKey := retained.retained.2.issuerRead
  unfold readCredentialIssuerKey at hKey
  rw [(readParsedMessage_provenance hp).1] at hKey
  change (readSelectedCredential request.credentialIndex parsed.fields.env >>= fun selected =>
    readBlsIssuerKey (bytes selected.credential.issuerPk)) = _ at hKey
  rw [hEnvFields, retained.selectionRead] at hKey
  change readBlsIssuerKey (bytes retained.selected.credential.issuerPk) = _ at hKey
  rwa [retained.credentialMatch.issuer] at hKey

/-- The successful original BBS/EPH verifier produces an output for the
    concrete native assembly at the independently decoded issuer key. -/
theorem readBbsEphOutput_of_combined {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    {profile : Profile} (r : BbsEphRequest limbs coreCount L) (envelope : Octets) (presentation : ByteArray)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (messageHash : ByteArray → P256Scalar) (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc)
    (key : readBlsIssuerKey (bytes r.scope.issuerKey) = some r.issuer)
    (accepted : checkBbsAndEph r.transfer r.layout r.nonce r.scope r.disclosures envelope presentation
      r.generators r.pedersen pairing bp2 r.hashToScalar messageHash answer = true) :
    ∃ o, readBbsEphOutput r envelope presentation = some o ∧
      checkRetainedBbs o.retained r.generators r.pedersen pairing bp2 r.hashToScalar = true ∧
      checkConcreteEPH messageHash r.pedersen answer o.retained.retained.2.statement o.retained.retained.2.wire = true := by
  unfold checkBbsAndEph at accepted
  split at accepted
  · cases accepted
  next retained hRead =>
    obtain ⟨hBbs, hEph⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨bbs, hPrepared, _⟩ := (checkRetainedBbs_iff _ _ _ _ _ _).mp hBbs
    obtain ⟨_, _, hRetainedIssuer, _⟩ := readBbsVerifierInput_original hPrepared
    have hIssuer := hRetainedIssuer.trans (Option.some.inj (retained.read_scopeIssuer.symm.trans key))
    refine ⟨⟨envelope, presentation, retained, bbs, hRead, hPrepared, hIssuer⟩, ?_, hBbs, hEph⟩
    unfold readBbsEphOutput
    split
    next hNone => rw [hRead] at hNone; cases hNone
    next other hSome =>
      have hSame : other = retained := Option.some.inj (hSome.symm.trans hRead)
      subst other
      split
      next hNone => rw [hPrepared] at hNone; cases hNone
      next other hOther =>
        have hSame : other = bbs := Option.some.inj (hOther.symm.trans hPrepared)
        subst other
        simp [hIssuer]

variable (r : BbsEphRequest limbs coreCount L)

abbrev BbsEphRequest.bbsPortRequest : BbsPortRequest L coreCount :=
  configuredBbsPortRequest r.layout r.nonce r.scope r.generators r.pedersen

abbrev BbsEphRequest.codec := concreteBindingCodec (reps := r.transfer.reps) r.layout r.nonce

/-- The concrete EPH slot is read directly from the original output. -/
def bbsEphDevicePort : CanonicalDevicePort r.codec (BbsEphOutput r) :=
  ⟨fun o => o.retained.retained.2.statement, fun o => o.retained.retained.2.wire.first,
    fun o => o.retained.retained.2.wire.responses⟩

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)

abbrev BbsEphRequest.pairingData : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT :=
  ⟨pairing, bp2, r.issuer⟩

def bbsEphScalarPort : ScalarVerifierPort (BbsEphOutput r) :=
  bbsScalarVerifierPort r.bbsPortRequest r.width (r.pairingData pairing bp2)
    (fun o => BbsPortStatement.ofNative L coreCount o.bbs.statement) (fun o => o.bbs.proof)

variable (otherScalar : Fin 2 → ScalarVerifierPort (BbsEphOutput r))

def bbsEphScalarPorts : Fin 3 → ScalarVerifierPort (BbsEphOutput r) :=
  Fin.cases (bbsEphScalarPort r pairing bp2) otherScalar

variable {I : Issuer BLSScalar BlsG1 L} (issuer : I.PK)
variable (honestKey : ∀ k, issuer = I.pk k → r.issuer = I.sk k • bp2)
variable (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0)
variable (otherPlugins : (i : Fin 2) → ScalarPluginPort (otherScalar i) r.pedersen)
variable (outsideChecks : BbsEphOutput r → Bool)

/-- Assemble the existing canonical verifier with actual BBS and EPH slots.
    The two additional scalar slots and the outside checks belong to their
    existing verification interfaces. -/
def bbsEphPreNonceVerifier : PreNonceVerifier BlsG1 TomPoint (BbsEphOutput r) limbs coreCount L r.transfer I
    r.pedersen where
  codec := r.codec
  device := bbsEphDevicePort r
  scalar := bbsEphScalarPorts r pairing bp2 otherScalar
  core := bbsScalarCorePort r.bbsPortRequest r.width (r.pairingData pairing bp2)
    (fun (o : BbsEphOutput r) => BbsPortStatement.ofNative L coreCount o.bbs.statement) (fun o => o.bbs.proof)
    I issuer honestKey nondegenerate
  plugins := otherPlugins
  ok := outsideChecks

local notation "V" => bbsEphPreNonceVerifier (r := r) (pairing := pairing) (bp2 := bp2)
  (otherScalar := otherScalar) (I := I) (issuer := issuer) (honestKey := honestKey)
  (nondegenerate := nondegenerate) (otherPlugins := otherPlugins) (outsideChecks := outsideChecks)

/-- The core and EPH slots use the identical typed commitments from the
    chosen credential of one successfully read output. -/
theorem bbsEphPreNonceVerifier_coreDecoded (o : BbsEphOutput r) :
    (V).core.commitments (((V).scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement o)).coreCommitments := by
  have hBbs := congrArg Agm.Bbs.Stmt.C (readBbsVerifierInput_fitsPort o.bbsRead).2
  have hDevice := readBbsVerifierInput_commitmentPoints o.bbsRead
  exact hBbs.trans hDevice.symm

/-- The positions passed to native authentication are those of the original
    signed limbs in the request, in device order. -/
theorem bbsEphPreNonceVerifier_positions (o : BbsEphOutput r) :
    let indices := (V).core.committedIndexes (((V).scalar 0).statement o)
    ∃ hlen : indices.length = coreCount,
      ∀ j, indices[((V).codec.request.corePosition j).val]'(by
        simpa only [hlen] using ((V).codec.request.corePosition j).isLt) = r.layout.layout.limbsSignedIndex j := by
  refine ⟨List.length_ofFn, ?_⟩
  intro j
  change (List.ofFn r.layout.layout.indexes)[(r.layout.layout.position j).val]'(by simp) =
    r.layout.layout.limbsSignedIndex j
  simpa only [List.getElem_ofFn] using r.layout.layout.atPosition j

/-- Discharge the device wiring in the canonical socket. Date-range and
    pseudonym wiring remains the exact existing assumption on those ports. -/
theorem bbsEphPreNonceVerifier_wired {profile : Profile} (messageHash : ByteArray → P256Scalar)
    (otherWired : ∀ o, outsideChecks o = true → ∀ i : Fin 2,
      (∀ b ∈ (otherPlugins i).wire o, b < ((V).core.commitments (((V).scalar 0).statement o)).length) ∧
      (otherPlugins i).meaning.commits ((otherScalar i).statement o) =
        ((otherPlugins i).wire o).map (fun b => ((V).core.commitments (((V).scalar 0).statement o)).getD b 0)) :
    (CanonicalFourSlot.socket (profile := profile) (V).codec (V).scalar (V).device p256_order_annihilates
      messageHash r.pedersen tomGT tomHT (V).ok (V).core (V).plugins).Wired :=
  CanonicalFourSlot.socket_wired _ _ _ _ _ _ _ _ _ _ _
    (fun o _ => bbsEphPreNonceVerifier_coreDecoded r pairing bp2 otherScalar issuer honestKey nondegenerate
      otherPlugins outsideChecks o) otherWired

/-- The BBS and EPH slots use the original proof addresses. The EPH root
    address is the exact unhashed message and the five original tail blocks. -/
theorem bbsEphPreNonceVerifier_keys (o : BbsEphOutput r) :
    CanonicalFourSlot.keys (V).codec (V).scalar (V).device 0 o =
      .inl (bytes bbsChallengeDst, bytes o.bbs.challengePayload) ∧
    ∃ eph, readEPH limbs r.transfer o.retained.retained.2.wire.proof = some eph ∧
      CanonicalFourSlot.keys (V).codec (V).scalar (V).device (Fin.last 3) o =
        .inr (o.retained.retained.2.statement.val, eph.tail) := by
  let s := BbsPortStatement.ofNative L coreCount o.bbs.statement
  have hStmt := (readBbsVerifierInput_fitsPort o.bbsRead).2
  have hFirst := bbsPortFs_first_native r.bbsPortRequest (r.pairingData pairing bp2) s o.bbs.proof
  change (bbsPortFirstMsg r.bbsPortRequest s o.bbs.proof).native = Agm.Bbs.firstMsg (s.native r.bbsPortRequest)
    o.bbs.proof at hFirst
  have hPayload : bbsPortPayload r.bbsPortRequest s (bbsPortFirstMsg r.bbsPortRequest s o.bbs.proof) =
      bytes o.bbs.challengePayload := by
    unfold bbsPortPayload BbsVerifierInput.challengePayload
    rw [hFirst, hStmt]
  constructor
  · change scalarKey 0 (bbsPortPayload r.bbsPortRequest s (bbsPortFirstMsg r.bbsPortRequest s o.bbs.proof)) = _
    rw [hPayload]
    rfl
  · obtain ⟨eph, _, hProof, _, _, _, hAddress, _⟩ := retainEPH_binding o.retained.retained.2.wire.parsed
    exact ⟨eph, hProof, congrArg Sum.inr hAddress⟩

variable {profile : Profile}

/-- The two other scalar slots supply their actual oracle answers. The BBS
    and EPH slots consume their challenge and derived answers directly. -/
def bbsEphReplies (bbs : BLSScalar) (other : Fin 2 → Nat)
    (device : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc) :
    Fin 4 → Nat ⊕ DeviceAnswer profile limbs r.transfer.reps r.transfer.bc :=
  Fin.lastCases (.inr device) (Fin.cases (.inl bbs.val) (fun i => .inl (other i)))

/-- Native four-slot acceptance is exactly the original BBS/EPH checks,
    together with the existing exterior and other-plugin checks. The BBS
    oracle answer is taken at the actual canonical challenge payload. -/
theorem bbsEphPreNonceVerifier_nativeAccepts_iff (messageHash : ByteArray → P256Scalar)
    (admissible : BbsEphOutput r → Prop) (o : BbsEphOutput r)
    (bbsAnswer : BLSScalar) (otherAnswers : Fin 2 → Nat)
    (deviceAnswer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc)
    (bbsHash : r.hashToScalar bbsChallengeDst o.bbs.challengePayload = some bbsAnswer) :
    nativeAccepts (profile := profile) (V).codec (V).scalar (V).device p256_order_annihilates
      messageHash r.pedersen tomGT tomHT (V).ok admissible o (bbsEphReplies r bbsAnswer otherAnswers deviceAnswer) = true ↔
    outsideChecks o = true ∧ admissible o ∧
    checkRetainedBbs o.retained r.generators r.pedersen pairing bp2 r.hashToScalar = true ∧
    checkConcreteEPH messageHash r.pedersen deviceAnswer o.retained.retained.2.statement
       o.retained.retained.2.wire = true ∧
    ∀ i : Fin 2, (otherScalar i).fs.accepts ((otherScalar i).statement o) ((otherScalar i).proof o)
      (otherAnswers i) = true := by
  classical
  let slot (i : Fin 4) := nativeCheckAt (profile := profile) (V).codec (V).scalar (V).device p256_order_annihilates
    messageHash r.pedersen tomGT tomHT i o (bbsEphReplies r bbsAnswer otherAnswers deviceAnswer i)
  have hBbs : slot 0 = true ↔
      checkRetainedBbs o.retained r.generators r.pedersen pairing bp2 r.hashToScalar = true := by
    change (bbsPortFs r.bbsPortRequest (r.pairingData pairing bp2)).accepts
      (BbsPortStatement.ofNative L coreCount o.bbs.statement) o.bbs.proof bbsAnswer.val = true ↔ _
    rw [bbsPortFs_accepts, (readBbsVerifierInput_fitsPort o.bbsRead).2]
    unfold checkRetainedBbs
    rw [o.bbsRead, checkBbsVerifierInput_iff, bbsHash, Option.some.injEq, o.issuer]
    rw [CompactFS.accepts, Bool.and_eq_true_iff, decide_eq_true_eq]
    exact and_congr_right (fun _ => eq_comm)
  have hDevice : slot (Fin.last 3) = true ↔
      checkConcreteEPH messageHash r.pedersen deviceAnswer o.retained.retained.2.statement
        o.retained.retained.2.wire = true := by
    have hNative := (checkConcreteEPH_iff messageHash r.pedersen deviceAnswer o.retained.retained.2.statement
      o.retained.retained.2.wire).symm
    exact Iff.trans (Iff.of_eq decide_eq_true_eq) hNative
  have hOther (i : Fin 2) : slot i.succ.castSucc =
      (otherScalar i).fs.accepts ((otherScalar i).statement o) ((otherScalar i).proof o) (otherAnswers i) := by
    fin_cases i <;> rfl
  have hAll : (List.finRange 4).all slot = true ↔
      slot 0 = true ∧ slot (Fin.last 3) = true ∧ ∀ i : Fin 2, slot i.succ.castSucc = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro checks
      exact ⟨checks 0, checks (Fin.last 3), fun i => checks i.succ.castSucc⟩
    · rintro ⟨h0, h3, other⟩ i
      fin_cases i
      · exact h0
      · exact other 0
      · exact other 1
      · exact h3
  change ((outsideChecks o && decide (admissible o)) && (List.finRange 4).all slot) = true ↔ _
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq, hAll, hBbs, hDevice]
  simp only [hOther]
  tauto

/-- The successful wire verifier supplies its own canonical BBS oracle reply
    to the native verifier. The remaining antecedent is exactly the outside
    checks and the two other slots, evaluated on the same original output. -/
theorem bbsEphPreNonceVerifier_nativeAccepts_of_combined (messageHash : ByteArray → P256Scalar)
    (admissible : BbsEphOutput r → Prop) (envelope : Octets) (presentation : ByteArray)
    (otherAnswers : Fin 2 → Nat) (deviceAnswer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc)
    (key : readBlsIssuerKey (bytes r.scope.issuerKey) = some r.issuer)
    (accepted : checkBbsAndEph r.transfer r.layout r.nonce r.scope r.disclosures envelope presentation
      r.generators r.pedersen pairing bp2 r.hashToScalar messageHash deviceAnswer = true) :
    ∃ o, readBbsEphOutput r envelope presentation = some o ∧
      r.hashToScalar bbsChallengeDst o.bbs.challengePayload = some o.bbs.proof.c ∧
      ((outsideChecks o = true ∧ admissible o ∧
        ∀ i : Fin 2, (otherScalar i).fs.accepts ((otherScalar i).statement o) ((otherScalar i).proof o)
          (otherAnswers i) = true) →
        nativeAccepts (profile := profile) (V).codec (V).scalar (V).device p256_order_annihilates
          messageHash r.pedersen tomGT tomHT (V).ok admissible o
          (bbsEphReplies r o.bbs.proof.c otherAnswers deviceAnswer) = true) := by
  obtain ⟨o, hWire, hBbs, hEph⟩ :=
    readBbsEphOutput_of_combined r envelope presentation pairing bp2 messageHash deviceAnswer key accepted
  obtain ⟨prepared, hPrep, _, hChallenge⟩ := (checkRetainedBbs_iff _ _ _ _ _ _).mp hBbs
  have hSame : prepared = o.bbs := Option.some.inj (hPrep.symm.trans o.bbsRead)
  subst prepared
  refine ⟨o, hWire, hChallenge, ?_⟩
  rintro ⟨hOutside, hAdmissible, hOther⟩
  exact (bbsEphPreNonceVerifier_nativeAccepts_iff r pairing bp2 otherScalar issuer honestKey nondegenerate
    otherPlugins outsideChecks messageHash admissible o o.bbs.proof.c otherAnswers deviceAnswer hChallenge).mpr
    ⟨hOutside, hAdmissible, hBbs, hEph, hOther⟩

end DeviceBinding.AcceptedTranscript

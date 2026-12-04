-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnnexRequestRegistration
import DeviceBinding.SigningOriginalLog

namespace DeviceBinding.AcceptedTranscript

open Socket CanonicalFourSlot

private theorem retainAnnexEPH_originalMessageFrame {G1 Tom : Type} {limbs coreCount L : Nat}
    {cfg : TransferConfig} {request : RegisteredRequest limbs coreCount L} {nonce : ByteArray}
    {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom}
    {outer : EnvelopeReadback} {proof : ByteArray}
    {s : (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt}
    {first : (bindingCodec (reps := cfg.reps) request nonce g1 tom).First}
    {responses : DeviceResponses limbs cfg.reps}
    (h : retainAnnexEPH cfg request nonce g1 tom outer proof = some (s, first, responses)) :
    ∃ eph, readEPH limbs cfg proof = some eph ∧
      frameDeviceMessage (annexDeviceMessageFields request nonce outer eph) = some s.val := by
  obtain ⟨eph, hEph, hNext⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨message, hFrame, hRetained⟩ := Option.bind_eq_some_iff.mp hNext
  have hParsed : retainEPH cfg request nonce g1 tom message proof = some (s, first, responses) := by
    simp [retainEPH, hEph, hRetained]
  obtain ⟨_, _, _, _, _, _, hAddress, _⟩ := retainEPH_binding hParsed
  have hMessage : s.val = message := congrArg Prod.fst hAddress
  refine ⟨eph, hEph, ?_⟩
  rwa [hMessage]

/-- Recover the original signing frame from the successful retained reader
    and exact selected proof. No source-side framing premise is needed here. -/
theorem BbsEphOutput.originalMessageFrame {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) :
    ∃ eph, readEPH limbs r.transfer (bytes o.retained.plugin.proof) = some eph ∧
      frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce o.retained.retained.1 eph) =
        some (signingTarget (bbsEphDevicePort r) o).message := by
  have h := o.retained.retentionRead
  have result {envelope : Octets} {proof : ByteArray}
      {retained : (outer : EnvelopeReadback) × ConcreteRetainedEPH r.transfer r.layout r.nonce outer}
      (hRead : retainConcreteAnnexEnvelope r.transfer r.layout r.nonce envelope proof = some retained) :
      ∃ eph, readEPH limbs r.transfer proof = some eph ∧
        frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce retained.1 eph) =
          some retained.2.statement.val := by
    obtain ⟨outer, _, hNext⟩ := Option.bind_eq_some_iff.mp hRead
    obtain ⟨concrete, hConcrete, hSome⟩ := Option.bind_eq_some_iff.mp hNext
    cases Option.some.inj hSome
    unfold retainConcreteAnnexEPH at hConcrete
    split at hConcrete
    · cases hConcrete
    next candidate hCandidate =>
      obtain ⟨s, first, responses⟩ := candidate
      split at hConcrete
      · cases hConcrete
      · cases Option.some.inj hConcrete
        exact retainAnnexEPH_originalMessageFrame hCandidate
  exact result h

/-- A successful registered read fixes the sampled public nonce, exact
    device target, and holder nonce in the original signing frame. -/
theorem registeredBbsEph_signingFrame {limbs coreCount L : Nat}
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {presentation sampledNonce : ByteArray}
    {registration : AnnexRequestRegistration base request}
    {o : BbsEphOutput registration.native}
    (read : readRegisteredBbsEphOutput base request envelope presentation = some ⟨registration, o⟩)
    (sampled : request.nonce = sampledNonce) :
    o.presentation = presentation ∧
    (DeviceCanonicalCodecs.Stmt.decoded registration.native.codec o.retained.retained.2.statement).nonce = sampledNonce ∧
    ∃ statement holderNonce, (signingTarget (bbsEphDevicePort registration.native) o).message =
      annexSigningMessageAddress statement sampledNonce holderNonce ∧ 16 ≤ sampledNonce.size ∧ 32 ≤ holderNonce.size := by
  have hPresentation : o.presentation = presentation := by
    unfold readRegisteredBbsEphOutput at read
    obtain ⟨_, _, hNext⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨x, hRead, hResult⟩ := Option.bind_eq_some_iff.mp hNext
    have readPresentation {r : BbsEphRequest limbs coreCount L} {x : BbsEphOutput r}
        (h : readBbsEphOutput r envelope presentation = some x) : x.presentation = presentation := by
      unfold readBbsEphOutput at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases Option.some.inj h
            rfl
          · cases h
    have hx := readPresentation hRead
    cases Option.some.inj hResult
    exact hx
  have hNonce := ((registration.native.codec.stmt_matches o.retained.retained.2.statement).2.2.2.2).trans sampled
  obtain ⟨eph, _, hFrame⟩ := o.originalMessageFrame
  obtain ⟨statement, hMessage, hHolder⟩ := frameDeviceMessage_signingAddress hFrame
  refine ⟨hPresentation, hNonce, statement, bytes eph.holderNonce, ?_, ?_, ?_⟩
  · simpa only [annexDeviceMessageFields, bytes_octets, registration.native_bounds.1, sampled] using hMessage
  · exact sampled ▸ registration.native_bounds.2.2.1
  · exact Nat.le_of_eq hHolder.symm

/-- An output of the retained reader obtains its domain at the configured
    issuer, canonical credential header and registered generators. -/
theorem BbsEphOutput.configuredDomainReply {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} (o : BbsEphOutput r) :
    r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) =
      some o.bbs.statement.domain := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hDomain⟩ := readBbsVerifierInput_original o.bbsRead
  rwa [o.retained.credentialMatch.issuer, o.retained.credentialMatch.header] at hDomain

section OriginalEvent

variable {limbs coreCount L : Nat} {profile : Profile}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- The selected original-presentation event. Read at the sampled request
    nonce, test the common registration guard and exact target in the original physical signing log, then
    check only the two selected native proof results. -/
noncomputable def registeredSelectedOriginalAccepts
    (base : BbsEphRequest limbs coreCount L) (request : AnnexPresentationRequest)
    (envelope : Octets) (presentation sampledNonce : ByteArray)
    (originalLog : Signing.Log P256Scalar ByteArray)
    (admissible : ∀ r : AnnexRequestRegistration base request, BbsEphOutput r.native → Prop)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (messageHash : ByteArray → P256Scalar) (answer : DeviceAnswer profile limbs base.transfer.reps base.transfer.bc) : Bool := by
  classical
  exact if request.nonce = sampledNonce then
    match readRegisteredBbsEphOutput base request envelope presentation with
    | none => false
    | some ⟨registration, o⟩ =>
      decide (admissible registration o ∧
        Signing.MessageFresh originalLog (signingTarget (bbsEphDevicePort registration.native) o).message) &&
      checkBbsVerifierInput pairing bp2 base.hashToScalar o.bbs &&
      checkConcreteEPH messageHash base.pedersen answer o.retained.retained.2.statement o.retained.retained.2.wire
  else false

/-- The prior selected pair transport can be connected to the same original
    physical freshness event using its checked registered output. -/
theorem registeredSelectedOriginalAccepts_of_checks
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {presentation sampledNonce : ByteArray}
    {registration : AnnexRequestRegistration base request}
    {o : BbsEphOutput registration.native}
    (originalLog : Signing.Log P256Scalar ByteArray)
    (admissible : ∀ r : AnnexRequestRegistration base request, BbsEphOutput r.native → Prop)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (messageHash : ByteArray → P256Scalar) (answer : DeviceAnswer profile limbs base.transfer.reps base.transfer.bc)
    (read : readRegisteredBbsEphOutput base request envelope presentation = some ⟨registration, o⟩)
    (sampled : request.nonce = sampledNonce)
    (scope : admissible registration o)
    (fresh : Signing.MessageFresh originalLog (signingTarget (bbsEphDevicePort registration.native) o).message)
    (bbs : checkBbsVerifierInput pairing bp2 base.hashToScalar o.bbs = true)
    (device : checkConcreteEPH messageHash base.pedersen answer o.retained.retained.2.statement
      o.retained.retained.2.wire = true) :
    registeredSelectedOriginalAccepts base request envelope presentation sampledNonce originalLog admissible pairing bp2
      messageHash answer = true := by
  classical
  simp only [registeredSelectedOriginalAccepts, ite_eq_left sampled, read, decide_eq_true (And.intro scope fresh), bbs, device, Bool.and_self]

/-- A different sampled nonce cannot pass the original selected event. -/
theorem registeredSelectedOriginalAccepts_rejects_nonce
    (base : BbsEphRequest limbs coreCount L) (request : AnnexPresentationRequest)
    (envelope : Octets) (presentation sampledNonce : ByteArray)
    (originalLog : Signing.Log P256Scalar ByteArray)
    (admissible : ∀ r : AnnexRequestRegistration base request, BbsEphOutput r.native → Prop)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (messageHash : ByteArray → P256Scalar) (answer : DeviceAnswer profile limbs base.transfer.reps base.transfer.bc)
    (different : request.nonce ≠ sampledNonce) :
    registeredSelectedOriginalAccepts base request envelope presentation sampledNonce originalLog admissible pairing bp2
      messageHash answer = false := by
  classical
  simp [registeredSelectedOriginalAccepts, different]

/-- A response on this exact original target in the physical signing log
    defeats freshness even if both selected proof checks pass. -/
theorem registeredSelectedOriginalAccepts_rejects_signedTarget
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    {envelope : Octets} {presentation sampledNonce : ByteArray}
    {registration : AnnexRequestRegistration base request}
    {o : BbsEphOutput registration.native}
    (originalLog : Signing.Log P256Scalar ByteArray)
    (admissible : ∀ r : AnnexRequestRegistration base request, BbsEphOutput r.native → Prop)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (messageHash : ByteArray → P256Scalar) (answer : DeviceAnswer profile limbs base.transfer.reps base.transfer.bc)
    (read : readRegisteredBbsEphOutput base request envelope presentation = some ⟨registration, o⟩)
    (signed : ∃ entry ∈ originalLog, entry.1 = (signingTarget (bbsEphDevicePort registration.native) o).message) :
    registeredSelectedOriginalAccepts base request envelope presentation sampledNonce originalLog admissible pairing bp2
      messageHash answer = false := by
  classical
  by_cases sampled : request.nonce = sampledNonce
  · have stale : ¬ Signing.MessageFresh originalLog (signingTarget (bbsEphDevicePort registration.native) o).message :=
      fun h => h signed
    simp [registeredSelectedOriginalAccepts, sampled, read, stale]
  · exact registeredSelectedOriginalAccepts_rejects_nonce base request envelope presentation sampledNonce originalLog
      admissible pairing bp2 messageHash answer sampled

variable {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
variable (registration : AnnexRequestRegistration base request)
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (otherScalar : Fin 2 → ScalarVerifierPort (BbsEphOutput registration.native))
variable {I : Issuer BLSScalar BlsG1 L} (issuer : I.PK)
variable (honestKey : ∀ k, issuer = I.pk k → registration.native.issuer = I.sk k • bp2)
variable (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0)
variable (otherPlugins : (i : Fin 2) → ScalarPluginPort (otherScalar i) registration.native.pedersen)
variable (outsideChecks : BbsEphOutput registration.native → Bool)

local notation "V" => bbsEphPreNonceVerifier registration.native pairing bp2 otherScalar issuer honestKey
  nondegenerate otherPlugins outsideChecks

/-- Discharge the reader geometry and issuer-domain predicates used by the
    enrolled bound. Only the configured issuer-domain answer and signed-index
    identity need to be identified with the issuance model. -/
theorem registeredBbsEph_originalReaderPremises (k : I.K) (signedIndex : Fin limbs → Fin L)
    (domain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
      some (I.dom issuer))
    (index : registration.native.layout.layout.limbsSignedIndex = signedIndex) :
    (∀ o, (V).ok o = true →
      (V).core.domain (((V).scalar 0).statement o) = I.dom ((V).core.pk (((V).scalar 0).statement o))) ∧
    (∀ o, (V).ok o = true →
      (V).core.commitments (((V).scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement o)).coreCommitments) ∧
    (∀ o, (V).ok o = true → (V).core.pk (((V).scalar 0).statement o) = I.pk k →
      ∃ len : ((V).core.committedIndexes (((V).scalar 0).statement o)).length = coreCount,
        ∀ j, ((V).core.committedIndexes (((V).scalar 0).statement o))[((V).codec.request.corePosition j).val]'
          (by simpa only [len] using ((V).codec.request.corePosition j).isLt) = signedIndex j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o _
    change o.bbs.statement.domain = I.dom issuer
    exact Option.some.inj (o.configuredDomainReply.symm.trans domain)
  · intro o _
    exact bbsEphPreNonceVerifier_coreDecoded registration.native pairing bp2 otherScalar issuer honestKey
      nondegenerate otherPlugins outsideChecks o
  · intro o _ _
    rw [← index]
    exact bbsEphPreNonceVerifier_positions registration.native pairing bp2 otherScalar issuer honestKey
      nondegenerate otherPlugins outsideChecks o

/-- Project the genuine full native acceptance on the original reader result.
    The sampled nonce and physical-original-log test are taken from the full
    event's own guard. The two other replies are used only by the antecedent. -/
theorem registeredFull_implies_selectedOriginal
    {envelope : Octets} {presentation sampledNonce : ByteArray}
    (o : BbsEphOutput registration.native)
    (originalLog : Signing.Log P256Scalar ByteArray)
    (messageHash : ByteArray → P256Scalar) (answer : DeviceAnswer profile limbs base.transfer.reps base.transfer.bc)
    (admissible : ∀ r : AnnexRequestRegistration base request, BbsEphOutput r.native → Prop)
    (bbsReply : BLSScalar) (otherReplies : Fin 2 → Nat)
    (read : readRegisteredBbsEphOutput base request envelope presentation = some ⟨registration, o⟩)
    (bbsHash : base.hashToScalar bbsChallengeDst o.bbs.challengePayload = some bbsReply)
    (full : nativeAccepts (profile := profile) (V).codec (V).scalar (V).device p256_order_annihilates
      messageHash base.pedersen tomGT tomHT (V).ok
      (fun z => admissible registration z ∧
        (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement z)).nonce = sampledNonce ∧
        Signing.MessageFresh originalLog (signingTarget (V).device z).message)
      o (bbsEphReplies registration.native bbsReply otherReplies answer) = true) :
    registeredSelectedOriginalAccepts base request envelope presentation sampledNonce originalLog admissible pairing bp2
      messageHash answer = true := by
  obtain ⟨_, ⟨hScope, hNonce, hFresh⟩, hBbs, hDevice, _⟩ :=
    (bbsEphPreNonceVerifier_nativeAccepts_iff registration.native pairing bp2 otherScalar issuer honestKey
      nondegenerate otherPlugins outsideChecks messageHash _ o bbsReply otherReplies answer bbsHash).mp full
  have hRegistered := verifiedDeviceNonce base.pedersen (V) request.nonce rfl o
  have sampled : request.nonce = sampledNonce := hRegistered.symm.trans hNonce
  unfold checkRetainedBbs at hBbs
  rw [o.bbsRead] at hBbs
  exact registeredSelectedOriginalAccepts_of_checks originalLog admissible pairing bp2 messageHash answer
    read sampled hScope hFresh hBbs hDevice

open OracleComp in
/-- Couple the full and selected events on the same original run. Each trace
    contributes its own sampled nonce, wire presentation, physical log and
    oracle replies to both predicates. -/
theorem registeredFull_original_le_selected {Trace : Type}
    (run : ProbComp Trace)
    (original : Trace → BbsEphOutput registration.native × Signing.Log P256Scalar ByteArray)
    (sampledNonce : Trace → ByteArray)
    (messageHash : ByteArray → P256Scalar)
    (bbsReply : Trace → BLSScalar) (otherReplies : Trace → Fin 2 → Nat)
    (answer : Trace → DeviceAnswer profile limbs base.transfer.reps base.transfer.bc)
    (admissible : ∀ r : AnnexRequestRegistration base request, BbsEphOutput r.native → Prop)
    (bbsHash : ∀ t ∈ support run,
      base.hashToScalar bbsChallengeDst (original t).1.bbs.challengePayload = some (bbsReply t)) :
    let full := fun t =>
      let (o, log) := original t
      nativeAccepts (profile := profile) (V).codec (V).scalar (V).device p256_order_annihilates
        messageHash base.pedersen tomGT tomHT (V).ok
        (fun z => admissible registration z ∧
          (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement z)).nonce = sampledNonce t ∧
          Signing.MessageFresh log (signingTarget (V).device z).message)
        o (bbsEphReplies registration.native (bbsReply t) (otherReplies t) (answer t))
    let selected := fun t =>
      let (o, log) := original t
      registeredSelectedOriginalAccepts base request o.envelope o.presentation (sampledNonce t) log
        admissible pairing bp2 messageHash (answer t)
    Pr{let t ← run}[full t = true] ≤ Pr{let t ← run}[selected t = true] := by
  dsimp only
  apply prEvent_mono_of_support
  intro t ht hFull
  have hRead : readRegisteredBbsEphOutput base request (original t).1.envelope (original t).1.presentation =
      some ⟨registration, (original t).1⟩ := by
    simp [readRegisteredBbsEphOutput, registration.read, (original t).1.read]
  exact registeredFull_implies_selectedOriginal registration pairing bp2 otherScalar issuer honestKey nondegenerate
    otherPlugins outsideChecks (original t).1 (original t).2 messageHash (answer t) admissible (bbsReply t)
    (otherReplies t) hRead (bbsHash t ht) hFull

end OriginalEvent

end DeviceBinding.AcceptedTranscript

namespace DeviceBinding.Signing

open OracleComp OracleSpec Star

/-- On support of the initial positional run, the retained freshness test
    uses the physical signer's very same original response log. -/
theorem signedPosRun_messageFresh_physical {H Chal F Msg Point O : Type}
    [DecidableEq H] [Inhabited Chal] [DecidableEq Msg] [Field F] [AddCommGroup Point] [Module F Point] [Fintype F]
    (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)
    {m : Nat} {Stmt Proof Commit : Fin m → Type}
    (S : StarSetting m Stmt Proof Commit H Chal O) (P : OracleComp (WithSigner H Chal F Msg) O)
    (q : Nat) (c : Fin (q + m) → Chal)
    (z : (RunOut m q (O × Log F Msg) × SigningCache F Msg) × Log F Msg)
    (hz : z ∈ support (Table.live xModOrder G hash d (signedPosRun S P q c) (fun _ => none) []))
    (message : Msg) :
    MessageFresh z.1.1.out.2 message ↔ MessageFresh z.2 message := by
  rw [signedPosRun_originalLog_eq xModOrder G hash d S P q c z hz]

end DeviceBinding.Signing

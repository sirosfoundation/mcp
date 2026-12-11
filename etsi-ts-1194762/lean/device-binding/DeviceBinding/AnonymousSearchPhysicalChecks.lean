-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchMatched
import DeviceBinding.AnonymousBbsPartnerReadback
import DeviceBinding.G9DeviceRequest

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryTransfer (RawSHA)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {R : Type} {L limbs coreCount T U V honest : Nat}

variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp (MultiUser.Ports honest) ByteArray)
variable (tape : TapeState) (reply : DigestReplies honest) (reads : List PrefixHashRead)
variable (rounds : R → SMRound) (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U) (ys : Fin V → BindingDigest)

/-- The gate on a parsed observation uses the registered BBS and native device
equations and the nonce width. The caller supplies any additional admission
and freshness checks on this same observation. -/
noncomputable def nativeSearchCheck (GT HT : TomPoint) (valid : base.transfer.Valid) (o : Obs) : Bool :=
  check o && localBbsOK base.pedersen v o && localDeviceOK base I v p GT HT valid o && decide (16 ≤ o.output.1.size)

theorem nativeSearchCheck_checks (GT HT : TomPoint) (valid : base.transfer.Valid) (o : Obs)
    (accepted : nativeSearchCheck base I v p check GT HT valid o = true) :
    check o = true ∧ localBbsOK base.pedersen v o = true ∧ localDeviceOK base I v p GT HT valid o = true ∧
      16 ≤ o.output.1.size := by
  simpa only [nativeSearchCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using accepted

/-- Runtime G9 and the parsed signing target use byte-identical messages for
every nonce-indexed BBS/EPH output. -/
theorem runtimePort_message (out : MultiUser.SelectedOutput base) :
    ((G9.runtimeDevicePort base (fun o : MultiUser.SelectedOutput base => o)).statement out).val =
      (signingTarget (bbsEphDevicePort {base with nonce := out.1}) out.2).message := rfl

theorem nativeSearchCheck_framed (GT HT : TomPoint) (valid : base.transfer.Valid)
    (message : ∀ out : MultiUser.SelectedOutput base, innerMessage base.pedersen v out =
      (signingTarget (bbsEphDevicePort {base with nonce := out.1}) out.2).message)
    (o : Obs) (accepted : nativeSearchCheck base I v p check GT HT valid o = true) :
    ∃ t n hn, innerMessage base.pedersen v o.output = deviceMessageAddress t n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size := by
  obtain ⟨eph,_,read⟩ := o.output.2.originalMessageFrame
  obtain ⟨stmt,frame,holder⟩ := frameDeviceMessage_signingAddress read
  refine ⟨stmt,o.output.1,bytes eph.holderNonce,?_,(nativeSearchCheck_checks base I v p check GT HT valid o accepted).2.2.2,
    Nat.le_of_eq holder.symm⟩
  rw [message]
  change _ = annexSigningMessageAddress stmt o.output.1 (bytes eph.holderNonce)
  simpa only [annexDeviceMessageFields,bytes_octets] using frame

/-- Inspect the original registered dispatch underlying an arbitrary successful
readPair leg. The envelope and parsed output are those selected on its wire. -/
theorem selectedReadback (sha : ByteArray → BindingDigest) (wire : ByteArray) (o : Obs)
    (hit : evalVerifierReads sha shake (MultiUser.parsedReadback base req source I v parsed p pk nonce wire) = some o) :
    ∃ (e : Octets) (reg : AnnexRequestRegistration base (req p pk nonce)) (out : BbsEphOutput reg.native),
      evalVerifierReads sha shake (source p pk nonce wire) = some e ∧
      readRegisteredBbsEphOutput base (req p pk nonce) e wire = some ⟨reg,out⟩ ∧
      o = fixedObservation (profile := p) base.pedersen v sha shake parsed ⟨(req p pk nonce).nonce,out⟩ := by
  have bindEval {X Y : Type} (P : OracleComp VerifierReads X) (next : X → OracleComp VerifierReads Y) :
      evalVerifierReads sha shake (P >>= next) = evalVerifierReads sha shake (next (evalVerifierReads sha shake P)) := by
    simp only [evalVerifierReads,simulateQ_bind]
    rfl
  unfold MultiUser.parsedReadback at hit
  rw [bindEval] at hit
  cases h : evalVerifierReads sha shake (source p pk nonce wire) with
  | none => rw [h] at hit; cases hit
  | some e =>
    rw [h] at hit
    dsimp only at hit
    cases read : readRegisteredBbsEphOutput base (req p pk nonce) e wire with
    | none => rw [read] at hit; cases hit
    | some sel =>
      obtain ⟨reg,out⟩ := sel
      rw [read] at hit
      simp only [registeredVerifierReads_eval,Option.some.injEq] at hit
      exact ⟨e,reg,out,rfl,read,hit.symm⟩

/-- Actual registered dispatch supplies the nonce guard. A full local score
and the additional admission predicate therefore pass the combined check. -/
theorem nativeSearchCheck_of_read (GT HT : TomPoint) (valid : base.transfer.Valid)
    (k : I.K) (schemaWidth : Nat) (sha : ByteArray → BindingDigest) (wire : ByteArray)
    (o : Obs) (log : SigningLog)
    (hit : evalVerifierReads sha shake (MultiUser.parsedReadback base req source I v parsed p pk nonce wire) = some o)
    (accepted : registeredScore (profile := p) base.pedersen v GT HT valid k schemaWidth nonce (o,log) = true)
    (admit : check o = true) : nativeSearchCheck base I v p check GT HT valid o = true := by
  obtain ⟨env,reg,out,_,_,one⟩ := selectedReadback base I v parsed req source p pk nonce shake sha wire o hit
  have nsize : 16 ≤ o.output.1.size := by
    rw [one]
    exact reg.native_bounds.2.2.1
  simp only [nativeSearchCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨admit,scored_localBbsOK base.pedersen v GT HT valid k schemaWidth nonce o log accepted⟩,
    scored_localDeviceOK base I v p nonce GT HT valid k schemaWidth o log accepted⟩,nsize⟩

private theorem fixedPhysicalBits (sha : ByteArray → BindingDigest) (valid : base.transfer.Valid)
    (o : Obs) (fixed : o = fixedObservation (profile := p) base.pedersen v sha shake parsed o.output) :
    (observationAnswer p valid o).2.smBit = ShakeProjection.bitsEquiv (shake (ShakeProjection.address o.binding)) := by
  have binding := congrArg InnerDigestNative.Observation.binding fixed
  conv_lhs => rw [fixed]
  let d := selectedRoot base.pedersen v sha parsed o.output
  change (projectDeviceTuple p limbs base.transfer.reps base.transfer.bc _ (d,fixedVerifierWords sha shake p limbs base.transfer.reps d)).2.smBit = _
  rw [ShakeProjection.projectVerifier_smBit,binding]
  rfl

/-- On the two actual registered byte reads, a changed SHAKE word at their
common parsed binding root changes an observed SM bit. The only possible
anchor failures are the two SHA collisions on these same outputs. Both native
checks use the same physical SHA over signed messages. -/
theorem physicalChecks (sha : ByteArray → BindingDigest) (valid : base.transfer.Valid) (GT HT : TomPoint)
    (left right : ByteArray) (a b : Obs) (k : BindingDigest) (word : Prefix128)
    (orig : evalVerifierReads sha shake (MultiUser.parsedReadback base req source I v parsed p pk nonce left) = some a)
    (child : evalVerifierReads sha (Function.update shake (ShakeProjection.address k) word)
      (MultiUser.parsedReadback base req source I v parsed p pk nonce right) = some b)
    (rootA : a.binding = k) (rootB : b.binding = k) (neq : word ≠ shake (ShakeProjection.address k))
    (okA : localDeviceOK base I v p GT HT valid a = true) (okB : localDeviceOK base I v p GT HT valid b = true) :
    commonDeviceChecks (profile := p) base.pedersen v sha GT HT valid a ∧
      commonDeviceChecks (profile := p) base.pedersen v sha GT HT valid b ∧
      (∃ i, (observationAnswer p valid a).2.smBit i ≠ (observationAnswer p valid b).2.smBit i) ∧
      (sharesAnchor base.pedersen v a.output b.output ∨ anchorCollision base.pedersen v sha parsed a b) := by
  let repl := Function.update shake (ShakeProjection.address k) word
  have actual (table : ByteArray → Prefix128) (bytes : ByteArray) (o : Obs)
      (hit : evalVerifierReads sha table (MultiUser.parsedReadback base req source I v parsed p pk nonce bytes) = some o) :
      o = fixedObservation (profile := p) base.pedersen v sha table parsed o.output := by
    obtain ⟨e,reg,out,_,_,one⟩ := selectedReadback base I v parsed req source p pk nonce table sha bytes o hit
    rw [one]
    rfl
  have oa := actual shake left a orig
  have ob := actual repl right b child
  have ba := fixedPhysicalBits base I v parsed p shake sha valid a oa
  have bb := fixedPhysicalBits base I v parsed p repl sha valid b ob
  rw [rootA] at ba
  rw [rootB,show repl (ShakeProjection.address k) = word from Function.update_self ..] at bb
  refine ⟨localDeviceOK_common base I v p sha GT HT valid a okA (congrArg InnerDigestNative.Observation.inner oa),
    localDeviceOK_common base I v p sha GT HT valid b okB (congrArg InnerDigestNative.Observation.inner ob),?_,?_⟩
  · by_contra! same
    exact neq (ShakeProjection.bitsEquiv.injective (bb.symm.trans ((funext same).symm.trans ba)))
  · apply sameRoot_anchor_or_collision base.pedersen v sha parsed a.output b.output
    exact (congrArg InnerDigestNative.Observation.binding oa).symm.trans
      ((rootA.trans rootB.symm).trans (congrArg InnerDigestNative.Observation.binding ob))

end DeviceBinding.AnonymousEnrollment.Search

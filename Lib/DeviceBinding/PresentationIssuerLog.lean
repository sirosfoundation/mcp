-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalAuthentication

/-! # Original authentication with the issuing key's credential log

For this variant the target selection requires registration and original message
freshness. It has no application-supplied label for the hidden credential. The
log must include every successful issuance under the core issuer key and
generators to interpret absence as a BBS forgery. An entry records the domain
and the entire issued message vector. Enrollment metadata comes from successful
issuance and ties those messages to the registered device key at the checked
positions. If the matching record identifies a different enrollment, a
presentation can be accepted without authenticating the challenged device.
The restricted game excludes this case by selecting one device enrollment for
the admitted issuance domain and schema. In the byte-level model,
`ep-issued-device-key-is-signed-block` certifies the ordered successful issuance
values and the recovered canonical P-256 point. The ACL2 theorem
`ep-device-presentation-coordinate-wiring` supplies the exact EV-3 index
readback. Their transport must preserve the issuer's domain, full signed BLS
vector, selected schema attribute, and canonical coordinates across provers.
The log contains all successful issuances under this issuer key and generators
against which core signature forgery is counted, including any other enrolled
device. The scope predicate checks, for the admitted domain and schema, that
those records carry this key and its issued limb vector.
-/

namespace DeviceBinding.CanonicalFourSlot
open Star Socket

set_option exponentiation.threshold 1024

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (messageHash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "LoggedOutput" => Output × Signing.Log P256Scalar ByteArray
local notation "ReplayProof" => ReplayProofAt codec scalar profile
local notation "S" => setting (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins

variable {Q : P256Point}

/-- The public original-pass guard without a hidden-credential label. -/
def PresentationRegistrationFresh (schemaWidth : Nat) (base : LoggedOutput) : Prop :=
  DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg ∧
    Signing.MessageFresh base.2 (presentationRawTarget device base).message

/-- The guarded original target for the issuer-log callback. All terms are fixed before
    replay. Attribution of the signed credential is decided by the outcome split. -/
noncomputable def presentationIssuerLogTarget (schemaWidth : Nat) (base : LoggedOutput) :
    Option (Signing.LateTarget P256Point ByteArray) := by
  classical
  exact if PresentationRegistrationFresh device schemaWidth base then some (presentationRawTarget device base) else none

/-- An issuance record has the target enrolled point and its signed values reproduce
    the target's issued limb vector in the exact EV-3 order. -/
def IssuanceAgrees (enrollment : DeviceEnrollment cfg.bx Q) (o : Out) (r : PresentationIssuance L) : Prop :=
  r.publicKey = Q ∧
    issuedDeviceValues (deviceWire codec) (core.committedIndexes ((scalar 0).statement o)) r.messages =
      enrollment.issuedLimbs

/-- Read the signed limb vector in attribute order using the same natural positions
    that the commitment view uses. The position proof also rules out default reads. -/
theorem issuedDeviceValues_at_positions {count : Nat} (indexes : List (Fin L))
    (position : Fin limbs → Fin count) (signedIndex : Fin limbs → Fin L)
    (messages : Fin L → BLSScalar) (hlen : indexes.length = count)
    (hposition : ∀ j, indexes[(position j).val]'(by simpa only [hlen] using (position j).isLt) = signedIndex j) :
    issuedDeviceValues (List.ofFn fun j => (position j).val) indexes messages =
      List.ofFn (fun j => (messages (signedIndex j)).val) := by
  rw [issuedDeviceValues, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have hj : (position j).val < (indexes.map messages).length := by
    simpa only [List.length_map, hlen] using (position j).isLt
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ hj, List.getElem_map, hposition j]

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Supply the attribution test from a successful issuance and EV-3 readback
    of the original statement's core indexes. -/
theorem issuanceAgrees_of_ev3 (enrollment : DeviceEnrollment cfg.bx Q) (o : Out)
    (record : PresentationIssuance L) (signedIndex : Fin limbs → Fin L)
    (hlen : (core.committedIndexes ((scalar 0).statement o)).length = coreCount)
    (hposition : ∀ j, (core.committedIndexes ((scalar 0).statement o))[(codec.request.corePosition j).val]'
      (by simpa only [hlen] using (codec.request.corePosition j).isLt) = signedIndex j)
    (hkey : record.publicKey = Q)
    (hissued : List.ofFn (fun j => (record.messages (signedIndex j)).val) = enrollment.issuedLimbs) :
    IssuanceAgrees (codec := codec) scalar pg core enrollment o record := by
  exact ⟨hkey, (issuedDeviceValues_at_positions _ codec.request.corePosition signedIndex
    record.messages hlen hposition).trans hissued⟩

/-- An actual, valid extracted BBS signature on a domain and signed vector absent
    from the issuing key's successful issuance log. -/
def PresentationUnissuedCore (k : I.K) (issued : List (PresentationIssuance L))
    (base : LoggedOutput) (π₂ : ReplayProof) : Prop :=
  let dom := core.domain ((scalar 0).statement base.1.1)
  ∃ ops m A e, (X).coreRes base.1 (π₂ 0) = .sig ops m A e ∧ SigEq core.sg dom (I.sk k) m A e ∧
    ¬ ∃ r ∈ issued, r.domain = dom ∧ r.messages = m

/-- The actual extracted signature matches a successful issuer log entry, and no
    matching entry attributes it to this enrollment through the same signed view. -/
def PresentationOtherIssuance (enrollment : DeviceEnrollment cfg.bx Q) (issued : List (PresentationIssuance L))
    (base : LoggedOutput) (π₂ : ReplayProof) : Prop :=
  let dom := core.domain ((scalar 0).statement base.1.1)
  ∃ ops m A e, (X).coreRes base.1 (π₂ 0) = .sig ops m A e ∧
    (∃ r ∈ issued, r.domain = dom ∧ r.messages = m) ∧
    ¬ ∃ r ∈ issued, r.domain = dom ∧ r.messages = m ∧ IssuanceAgrees (codec := codec) scalar pg core enrollment base.1.1 r

/-- A single-device issuance domain for the original schema and verified registry.
    This is a restriction on the issuer's eligible records, independent of the
    extractor and the contents of the replay. -/
def SingleEnrollmentIssuances (enrollment : DeviceEnrollment cfg.bx Q) (issued : List (PresentationIssuance L))
    (o : Out) : Prop :=
  ∀ r ∈ issued, r.domain = core.domain ((scalar 0).statement o) →
    IssuanceAgrees (codec := codec) scalar pg core enrollment o r

/-- The actual core return either has the target signed limb values, contains an
    unissued valid BBS signature, or identifies an issuance outside the target. -/
private theorem classifyCoreIssuance (k : I.K) (enrollment : DeviceEnrollment cfg.bx Q)
    (issued : List (PresentationIssuance L)) (base : LoggedOutput) (π₂ : ReplayProof)
    (hjoint : (X).JointConclusion k base.1 π₂) :
    enrollment.matchesCore ((X).wire 2 base.1) ((X).coreRes base.1 (π₂ 0)) ∨
    PresentationUnissuedCore device scalar messageHash pg GT HT ok core plugins k issued base π₂ ∨
    PresentationOtherIssuance device scalar messageHash pg GT HT ok core plugins enrollment issued base π₂ := by
  classical
  let dom := core.domain ((scalar 0).statement base.1.1)
  cases hc : (X).coreRes base.1 (π₂ 0) with
  | key e => simp [DeviceEnrollment.matchesCore]
  | genRel m => simp [DeviceEnrollment.matchesCore]
  | sig ops m A e =>
      have hcore := hjoint.1
      rw [hc] at hcore
      have hopen : ops.map Prod.fst = (core.committedIndexes ((scalar 0).statement base.1.1)).map m := hcore.2.1
      by_cases hagree : ∃ r ∈ issued, r.domain = dom ∧ r.messages = m ∧
          IssuanceAgrees (codec := codec) scalar pg core enrollment base.1.1 r
      · obtain ⟨r, _, _, hm, _, hv⟩ := hagree
        have hvalues : wiredDeviceLimbValues (deviceWire codec) ops = enrollment.issuedLimbs :=
          (wiredDeviceLimbValues_eq_issued (deviceWire codec) ops _ m hopen).trans (hm ▸ hv)
        left
        intro ops' m' A' e' he
        cases he
        exact hvalues
      · by_cases hissued : ∃ r ∈ issued, r.domain = dom ∧ r.messages = m
        · exact Or.inr (Or.inr ⟨ops, m, A, e, hc, hissued, hagree⟩)
        · exact Or.inr (Or.inl ⟨ops, m, A, e, hc, hcore.2.2.2, hissued⟩)

/-- Named bad events for the returned value of the signing client's extractor. -/
def PresentationIssuerBad (k : I.K) (issued : List (PresentationIssuance L))
    (retained : Option (LoggedOutput × ReplayProof)) : Prop :=
  PresentationBad device scalar messageHash pg GT HT ok core plugins k retained ∨
    ∃ base π₂, retained = some (base, π₂) ∧
      PresentationUnissuedCore device scalar messageHash pg GT HT ok core plugins k issued base π₂

variable [DecidableEq G1] [DecidableEq Tom]

/-- The registered/fresh original run and its actual compatible replay result give
    an enrolled-key win, a named extraction break, a valid unissued core signature,
    or a credential issued outside the target device scope. -/
theorem presentation_issuerLog_originalWin_split
    (hwired : (X).Wired) (k : I.K) (enrollment : DeviceEnrollment cfg.bx Q)
    (issued : List (PresentationIssuance L)) (schemaWidth : Nat)
    (base : LoggedOutput) (π₂ : ReplayProof) (retained : Option (LoggedOutput × ReplayProof))
    (originalLog allLog : Signing.Log P256Scalar ByteArray)
    (hretained : retained = some (base, π₂)) (hlog : base.2 = originalLog)
    (hok : (S).ok base.1 = true) (hpk : (X).pkOf ((S).stmt 0 base.1) = I.pk k)
    (hpair : CompatPairs (Signing.loggedSetting S) (X).slot base π₂)
    (heligible : PresentationRegistrationFresh device schemaWidth base) :
    let _ := p256ScalarModule p256_order_annihilates
    Signing.LateOriginalWin p256XModOrder p256Generator Q messageHash
      ⟨presentationIssuerLogTarget device schemaWidth base,
        presentationRecover device scalar messageHash pg GT HT ok core plugins retained, originalLog, allLog⟩ ∨
    PresentationBad device scalar messageHash pg GT HT ok core plugins k retained ∨
    PresentationUnissuedCore device scalar messageHash pg GT HT ok core plugins k issued base π₂ ∨
    PresentationOtherIssuance device scalar messageHash pg GT HT ok core plugins enrollment issued base π₂ := by
  let _ := p256ScalarModule p256_order_annihilates
  dsimp only
  have hp := (Signing.loggedSetting_compatPairs S (X).slot base π₂).mp hpair
  have hjoint := jointMeaning X
    (socket_coreSound codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins)
    (socket_plugSound codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins)
    hwired k base.1 π₂ hok hpk hp
  rcases classifyCoreIssuance device scalar messageHash pg GT HT ok core plugins k enrollment issued base π₂ hjoint
    with henrolled | hunissued | hother
  · have hfresh : Signing.MessageFresh originalLog (signingTarget device base.1.1).message :=
      hlog ▸ heligible.2
    rcases selectedLateOriginalWin_or_break device scalar p256_order_annihilates messageHash pg GT HT ok core plugins
      k Q enrollment base.1 π₂ originalLog allLog hp hjoint henrolled hfresh with hwin | hbad
    · left
      simpa only [selectedLateOutcome, presentationIssuerLogTarget, ite_eq_left heligible, presentationRawTarget,
        presentationRecover, hretained, Option.bind] using hwin
    · exact Or.inr (Or.inl ⟨base, π₂, hretained, hbad⟩)
  · exact Or.inr (Or.inr (Or.inl hunissued))
  · exact Or.inr (Or.inr (Or.inr hother))

/-- If all successful issuances in the original domain and schema refer to the
    one honest enrollment, the outside-enrollment branch is impossible. -/
theorem presentation_singleEnrollment_originalWin_or_break
    (hwired : (X).Wired) (k : I.K) (enrollment : DeviceEnrollment cfg.bx Q)
    (issued : List (PresentationIssuance L)) (schemaWidth : Nat)
    (base : LoggedOutput) (π₂ : ReplayProof) (retained : Option (LoggedOutput × ReplayProof))
    (originalLog allLog : Signing.Log P256Scalar ByteArray)
    (hretained : retained = some (base, π₂)) (hlog : base.2 = originalLog)
    (hok : (S).ok base.1 = true) (hpk : (X).pkOf ((S).stmt 0 base.1) = I.pk k)
    (hpair : CompatPairs (Signing.loggedSetting S) (X).slot base π₂)
    (heligible : PresentationRegistrationFresh device schemaWidth base)
    (hsingle : SingleEnrollmentIssuances (codec := codec) scalar pg core enrollment issued base.1.1) :
    let _ := p256ScalarModule p256_order_annihilates
    Signing.LateOriginalWin p256XModOrder p256Generator Q messageHash
      ⟨presentationIssuerLogTarget device schemaWidth base,
        presentationRecover device scalar messageHash pg GT HT ok core plugins retained, originalLog, allLog⟩ ∨
    PresentationIssuerBad device scalar messageHash pg GT HT ok core plugins k issued retained := by
  let _ := p256ScalarModule p256_order_annihilates
  dsimp only
  rcases presentation_issuerLog_originalWin_split device scalar messageHash pg GT HT ok core plugins hwired k
    enrollment issued schemaWidth base π₂ retained originalLog allLog hretained hlog hok hpk hpair heligible
    with hwin | hbad | hunissued | hother
  · exact Or.inl hwin
  · exact Or.inr (Or.inl hbad)
  · exact Or.inr (Or.inr ⟨base, π₂, hretained, hunissued⟩)
  · obtain ⟨_, _, _, _, _, ⟨r, hr, hdom, hm⟩, hnone⟩ := hother
    exact (hnone ⟨r, hr, hdom, hm, hsingle r hr hdom⟩).elim

end DeviceBinding.CanonicalFourSlot

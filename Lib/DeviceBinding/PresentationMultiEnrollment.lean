-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PresentationIssuerLog

/-! # Original-target attribution with multiple device enrollments

The registered schema reserves one signed message position for a public
enrollment selector. At issuance the issuer sets its value from the enrollment
registry. The original pass checks the exact disclosure at that position, and
the core soundness theorem forces any extracted signature to contain the same
value. The registry need only separate the challenged enrollment's selector
from every other enrollment's selector. Its device indexes are the schema's
ordered signed positions of the EV-3 device limbs.

The successful-issuance list covers the issuing key and generators. For the
registered schema its entries carry the issuer's selector, key, and limb
invariants. Several enrollments, and several credentials for an enrollment,
can use one issuer domain. The deterministic reduction applies to the actual
compatible pair. The issuing service, original parser for the augmented schema,
and the probability of finding a compatible pair are separate obligations.
A public selector reveals its value at each presentation and can link repeated
presentations that use the same value.
-/

namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 1024

/-- A fixed schema reserves a disclosed selector position apart from its ordered
    committed device limbs. -/
structure PresentationEnrollmentRegistry (Id : Type) (L width limbs : Nat) where
  selectorIndex : Fin L
  selector : Id → BLSScalar
  deviceIndex : Fin limbs → Fin L
  selector_separate : ∀ j, selectorIndex ≠ deviceIndex j
  publicKey : Id → P256Point
  enrollment : ∀ id, DeviceEnrollment width (publicKey id)

namespace PresentationEnrollmentRegistry

variable {Id : Type} {L width limbs : Nat}

/-- The challenged selector identifies its enrollment among the registry entries. -/
def Separates (registry : PresentationEnrollmentRegistry Id L width limbs) (target : Id) : Prop :=
  ∀ id, registry.selector id = registry.selector target → id = target

theorem separates_of_injective (registry : PresentationEnrollmentRegistry Id L width limbs)
    (h : Function.Injective registry.selector) (target : Id) : registry.Separates target :=
  fun _ hselector => h hselector

end PresentationEnrollmentRegistry

/-- Issuance metadata tied to the actual signed vector at the configured schema. -/
structure RegisteredPresentationIssuance {Id : Type} {L width limbs : Nat}
    (registry : PresentationEnrollmentRegistry Id L width limbs) where
  owner : Id
  record : PresentationIssuance L
  selector_signed : record.messages registry.selectorIndex = registry.selector owner
  publicKey_matches : record.publicKey = registry.publicKey owner
  limbs_signed : List.ofFn (fun j => (record.messages (registry.deviceIndex j)).val) =
    (registry.enrollment owner).issuedLimbs

theorem RegisteredPresentationIssuance.owner_eq_of_signed_selector
    {Id : Type} {L width limbs : Nat} {registry : PresentationEnrollmentRegistry Id L width limbs}
    (entry : RegisteredPresentationIssuance registry) {target : Id} (h : registry.Separates target)
    (hsigned : entry.record.messages registry.selectorIndex = registry.selector target) :
    entry.owner = target :=
  h _ (entry.selector_signed.symm.trans hsigned)

theorem RegisteredPresentationIssuance.limbs_of_signed_selector
    {Id : Type} {L width limbs : Nat} {registry : PresentationEnrollmentRegistry Id L width limbs}
    (entry : RegisteredPresentationIssuance registry) {target : Id} (h : registry.Separates target)
    (hsigned : entry.record.messages registry.selectorIndex = registry.selector target) :
    List.ofFn (fun j => (entry.record.messages (registry.deviceIndex j)).val) =
      (registry.enrollment target).issuedLimbs :=
  entry.owner_eq_of_signed_selector h hsigned ▸ entry.limbs_signed

/-- The original public disclosures contain exactly one entry at the selector
    index, with the expected signed value. -/
def EnrollmentSelectorMatches {L : Nat} (index : Fin L) (value : BLSScalar)
    (disclosed : List (Fin L × BLSScalar)) : Prop :=
  disclosed.filter (fun jv => jv.1 == index) = [(index, value)]

theorem EnrollmentSelectorMatches.mem {L : Nat} {index : Fin L} {value : BLSScalar}
    {disclosed : List (Fin L × BLSScalar)} (h : EnrollmentSelectorMatches index value disclosed) :
    (index, value) ∈ disclosed := by
  have hm : (index, value) ∈ disclosed.filter (fun jv => jv.1 == index) := by
    rw [h]
    simp
  exact (List.mem_filter.mp hm).1

theorem EnrollmentSelectorMatches.value_eq {L : Nat} {index : Fin L} {a b : BLSScalar}
    {disclosed : List (Fin L × BLSScalar)} (ha : EnrollmentSelectorMatches index a disclosed)
    (hb : EnrollmentSelectorMatches index b disclosed) : a = b := by
  have heq : [(index, a)] = [(index, b)] := ha.symm.trans hb
  exact congrArg Prod.snd (List.cons.inj heq).1

namespace CanonicalFourSlot

variable {Id G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (messageHash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)
variable (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "LoggedOutput" => Output × Signing.Log P256Scalar ByteArray
local notation "ReplayProof" => ReplayProofAt codec scalar profile
local notation "S" => setting (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins

/-- The original core statement has the challenged enrollment's public selector. -/
def PresentationEnrollmentSelected (target : Id) (o : Out) : Prop :=
  EnrollmentSelectorMatches registry.selectorIndex (registry.selector target)
    (core.disclosed ((scalar 0).statement o))

/-- EV-3 position readback identifies the registered device message indexes in
    the original core statement. -/
def PresentationEnrollmentIndexes (o : Out) : Prop :=
  ∃ hlen : (core.committedIndexes ((scalar 0).statement o)).length = coreCount,
    ∀ j, (core.committedIndexes ((scalar 0).statement o))[(codec.request.corePosition j).val]'
      (by simpa only [hlen] using (codec.request.corePosition j).isLt) = registry.deviceIndex j

/-- Check the target against original registration, original signing log, and
    original public signed disclosures. This callback takes no issuer log or replay. -/
noncomputable def presentationMultiEnrollmentTarget (target : Id) (schemaWidth : Nat) (base : LoggedOutput) :
    Option (Signing.LateTarget P256Point ByteArray) := by
  classical
  exact if PresentationEnrollmentSelected scalar pg core registry target base.1.1 then
    presentationIssuerLogTarget device schemaWidth base else none

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem presentationMultiEnrollmentTarget_of_selected (target : Id) (schemaWidth : Nat)
    (base : LoggedOutput) (h : PresentationEnrollmentSelected scalar pg core registry target base.1.1) :
    presentationMultiEnrollmentTarget device scalar pg core registry target schemaWidth base =
      presentationIssuerLogTarget device schemaWidth base := by
  simp only [presentationMultiEnrollmentTarget, ite_eq_left h]

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem presentationMultiEnrollmentTarget_eq_some (target : Id) (schemaWidth : Nat)
    (base : LoggedOutput) (hselected : PresentationEnrollmentSelected scalar pg core registry target base.1.1)
    (heligible : PresentationRegistrationFresh device schemaWidth base) :
    presentationMultiEnrollmentTarget device scalar pg core registry target schemaWidth base =
      some (presentationRawTarget device base) := by
  rw [presentationMultiEnrollmentTarget_of_selected device scalar pg core registry target schemaWidth base hselected]
  simp only [presentationIssuerLogTarget, ite_eq_left heligible]

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The callback's observable success is equivalent to the original public
    checks, with the original message and presented point. -/
theorem presentationMultiEnrollmentTarget_eq_some_iff (target : Id) (schemaWidth : Nat)
    (base : LoggedOutput) (selected : Signing.LateTarget P256Point ByteArray) :
    presentationMultiEnrollmentTarget device scalar pg core registry target schemaWidth base = some selected ↔
      PresentationEnrollmentSelected scalar pg core registry target base.1.1 ∧
      PresentationRegistrationFresh device schemaWidth base ∧ presentationRawTarget device base = selected := by
  classical
  by_cases hs : PresentationEnrollmentSelected scalar pg core registry target base.1.1 <;>
    by_cases hf : PresentationRegistrationFresh device schemaWidth base <;>
    simp [presentationMultiEnrollmentTarget, presentationIssuerLogTarget, hs, hf]

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- An original disclosure of an unrelated enrollment cannot select the
    challenge target, even under the same issuer, domain, and schema. -/
theorem presentationMultiEnrollmentTarget_eq_none_of_other (target other : Id) (schemaWidth : Nat)
    (base : LoggedOutput) (hsep : registry.Separates target) (hother : other ≠ target)
    (h : PresentationEnrollmentSelected scalar pg core registry other base.1.1) :
    presentationMultiEnrollmentTarget device scalar pg core registry target schemaWidth base = none := by
  classical
  have hnot : ¬ PresentationEnrollmentSelected scalar pg core registry target base.1.1 :=
    fun ht => hother (hsep other (h.value_eq ht))
  simp only [presentationMultiEnrollmentTarget, ite_eq_right hnot]

/-- The original selector and core soundness rule out a replay extraction of an
    issuance owned by a different enrollment. The full vector match comes from
    the issuer-log split, and agreement uses the independently checked EV-3 indexes. -/
theorem presentation_otherIssuance_excluded (k : I.K) (target : Id)
    (issued : List (RegisteredPresentationIssuance registry)) (base : LoggedOutput) (π₂ : ReplayProof)
    (hpk : (X).pkOf ((S).stmt 0 base.1) = I.pk k)
    (hpair : CompatPairs (Signing.loggedSetting S) (X).slot base π₂)
    (hsep : registry.Separates target)
    (hselected : PresentationEnrollmentSelected scalar pg core registry target base.1.1)
    (hindexes : PresentationEnrollmentIndexes (codec := codec) scalar pg core registry base.1.1) :
    ¬ PresentationOtherIssuance device scalar messageHash pg GT HT ok core plugins
      (registry.enrollment target) (issued.map RegisteredPresentationIssuance.record) base π₂ := by
  rintro ⟨ops, m, A, e, hsig, ⟨r, hr, hdom, hm⟩, hnone⟩
  have hp := (Signing.loggedSetting_compatPairs S (X).slot base π₂).mp hpair
  have hc := socket_coreSound codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins
    k ((S).stmt 0 base.1) ((S).proof 0 base.1) (π₂ 0) hpk (hp 0)
  change coreHolds (X).sg (X).pg (I.sk k) (X).dom (X).coreC (X).cidx (X).discl ((S).stmt 0 base.1)
    ((X).coreRes base.1 (π₂ 0)) at hc
  rw [hsig] at hc
  have hsel : m registry.selectorIndex = registry.selector target := hc.2.2.1 _ hselected.mem
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hr
  have howner := entry.owner_eq_of_signed_selector hsep (congrFun hm _ |>.trans hsel)
  obtain ⟨hlen, hposition⟩ := hindexes
  apply hnone
  refine ⟨entry.record, List.mem_map.mpr ⟨entry, hentry, rfl⟩, hdom, hm, ?_⟩
  apply issuanceAgrees_of_ev3 scalar pg core (registry.enrollment target) base.1.1 entry.record
    registry.deviceIndex hlen hposition
  · rw [← howner]
    exact entry.publicKey_matches
  · rw [← howner]
    exact entry.limbs_signed

variable [DecidableEq G1] [DecidableEq Tom]

/-- For a selected challenged enrollment, the actual compatible replay gives
    an enrolled-key original win, a named extraction break, or a valid core
    signature on a vector absent from the successful-issuance log. -/
theorem presentation_multiEnrollment_originalWin_or_break
    (hwired : (X).Wired) (k : I.K) (target : Id)
    (issued : List (RegisteredPresentationIssuance registry)) (schemaWidth : Nat)
    (base : LoggedOutput) (π₂ : ReplayProof) (retained : Option (LoggedOutput × ReplayProof))
    (originalLog allLog : Signing.Log P256Scalar ByteArray)
    (hretained : retained = some (base, π₂)) (hlog : base.2 = originalLog)
    (hok : (S).ok base.1 = true) (hpk : (X).pkOf ((S).stmt 0 base.1) = I.pk k)
    (hpair : CompatPairs (Signing.loggedSetting S) (X).slot base π₂)
    (heligible : PresentationRegistrationFresh device schemaWidth base)
    (hsep : registry.Separates target)
    (hselected : PresentationEnrollmentSelected scalar pg core registry target base.1.1)
    (hindexes : PresentationEnrollmentIndexes (codec := codec) scalar pg core registry base.1.1) :
    let _ := p256ScalarModule p256_order_annihilates
    Signing.LateOriginalWin p256XModOrder p256Generator (registry.publicKey target) messageHash
      ⟨presentationMultiEnrollmentTarget device scalar pg core registry target schemaWidth base,
        presentationRecover device scalar messageHash pg GT HT ok core plugins retained, originalLog, allLog⟩ ∨
    PresentationIssuerBad device scalar messageHash pg GT HT ok core plugins k
      (issued.map RegisteredPresentationIssuance.record) retained := by
  let _ := p256ScalarModule p256_order_annihilates
  dsimp only
  rw [presentationMultiEnrollmentTarget_of_selected device scalar pg core registry target schemaWidth base hselected]
  rcases presentation_issuerLog_originalWin_split device scalar messageHash pg GT HT ok core plugins hwired k
    (registry.enrollment target) (issued.map RegisteredPresentationIssuance.record) schemaWidth base π₂ retained
    originalLog allLog hretained hlog hok hpk hpair heligible with hwin | hbad | hunissued | hother
  · exact Or.inl hwin
  · exact Or.inr (Or.inl hbad)
  · exact Or.inr (Or.inr ⟨base, π₂, hretained, hunissued⟩)
  · exact (presentation_otherIssuance_excluded device scalar messageHash pg GT HT ok core plugins registry
      k target issued base π₂ hpk hpair hsep hselected hindexes hother).elim

end CanonicalFourSlot
end DeviceBinding

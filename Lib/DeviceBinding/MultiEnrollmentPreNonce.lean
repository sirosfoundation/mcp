-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PresentationMultiEnrollment
import DeviceBinding.PreNonceIssuance
import DeviceBinding.CanonicalEnrollment

/-! # Pre-nonce issuance for multiple enrolled devices

The caller asks for a credential under any registered enrollment. The issuer
writes the enrollment selector into the reserved signed position, checks the
signed device limbs, and forwards admitted vectors to its real signing oracle.
The successful log retains the owner and the complete signed vector. The
presentation nonce is sampled after the last such request.
-/

namespace DeviceBinding.MultiEnrollmentPreNonce
open OracleComp OracleSpec Socket CanonicalFourSlot

variable {Id G1 State : Type} {L width limbs : Nat}
variable (registry : PresentationEnrollmentRegistry Id L width limbs)

/-- The caller supplies an enrollment and the proposed signed vector. The
issuer owns the selector position in that vector. -/
abbrev IssueSpec (Id G1 : Type) (L : Nat) := (Id × (Fin L → BLSScalar)) →ₒ Option (G1 × BLSScalar)

abbrev IssueLog := List (RegisteredPresentationIssuance registry)

abbrev Pre (PK : Type) := PK → (Id → P256Point) → OracleComp (unifSpec + IssueSpec Id G1 L) State

/-- The complete vector forwarded to the signer, with its issuer-set selector. -/
def signedMessages (owner : Id) (messages : Fin L → BLSScalar) : Fin L → BLSScalar :=
  Function.update messages registry.selectorIndex (registry.selector owner)

@[simp] theorem signedMessages_selector (owner : Id) (messages : Fin L → BLSScalar) :
    signedMessages registry owner messages registry.selectorIndex = registry.selector owner := by
  simp [signedMessages]

@[simp] theorem signedMessages_device (owner : Id) (messages : Fin L → BLSScalar) (j : Fin limbs) :
    signedMessages registry owner messages (registry.deviceIndex j) = messages (registry.deviceIndex j) := by
  exact Function.update_of_ne (Ne.symm (registry.selector_separate j)) _ _

/-- Metadata certifies the exact vector that would be offered to the issuer.
The same test is applied to every enrolled owner. -/
def admit (domain : BLSScalar) (owner : Id) (messages : Fin L → BLSScalar) :
    Option (RegisteredPresentationIssuance registry) :=
  let signed := signedMessages registry owner messages
  if h : matchesIssuedDeviceValues registry.deviceIndex (registry.enrollment owner).issuedLimbs signed = true then
    some {
      owner := owner
      record := ⟨registry.publicKey owner, domain, signed⟩
      selector_signed := signedMessages_selector registry owner messages
      publicKey_matches := rfl
      limbs_signed := of_decide_eq_true h }
  else none

/-- The original issuer game sees every signed vector in issuance order. -/
def messagesLog (log : IssueLog registry) : List (Fin L → BLSScalar) :=
  log.map (fun entry => entry.record.messages)

@[simp] theorem mem_messagesLog (log : IssueLog registry) (m : Fin L → BLSScalar) :
    m ∈ messagesLog registry log ↔ ∃ entry ∈ log, entry.record.messages = m := List.mem_map

/-- Enrolled owners can obtain credentials for any proposed vector with their
actual signed limbs, irrespective of the caller's proposed selector. -/
theorem admit_some (domain : BLSScalar) (owner : Id) (messages : Fin L → BLSScalar)
    (h : matchesIssuedDeviceValues registry.deviceIndex (registry.enrollment owner).issuedLimbs messages = true) :
    ∃ entry, admit registry domain owner messages = some entry ∧ entry.owner = owner ∧
      entry.record.domain = domain ∧ entry.record.messages = signedMessages registry owner messages := by
  have hw : matchesIssuedDeviceValues registry.deviceIndex (registry.enrollment owner).issuedLimbs
      (signedMessages registry owner messages) = true := by
    simpa only [matchesIssuedDeviceValues, signedMessages_device] using h
  simp only [admit, hw, dite_true]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem admit_sound (domain : BLSScalar) (owner : Id) (messages : Fin L → BLSScalar)
    (entry : RegisteredPresentationIssuance registry) (h : admit registry domain owner messages = some entry) :
    entry.owner = owner ∧ entry.record.domain = domain ∧ entry.record.messages = signedMessages registry owner messages := by
  unfold admit at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- Forward admitted requests through the standard BBS signing port. A
refusal from either the policy or the signer leaves the typed log alone. -/
def routeImpl (domain : BLSScalar) : QueryImpl (unifSpec + IssueSpec Id G1 L)
    (StateT (IssueLog registry) (OracleComp (unifSpec + SignSpec BLSScalar G1 L)))
  | .inl n => StateT.lift ((unifSpec + SignSpec BLSScalar G1 L).query (.inl n))
  | .inr (owner, messages) =>
    match admit registry domain owner messages with
    | none => pure none
    | some entry => do
      let reply ← StateT.lift ((unifSpec + SignSpec BLSScalar G1 L).query (.inr entry.record.messages))
      if reply.isSome then modify (entry :: ·)
      pure reply

/-- An executable reduction to the ordinary BBS oracle, producing typed
metadata independently of that oracle's full vector log. -/
def route (domain : BLSScalar) (p : OracleComp (unifSpec + IssueSpec Id G1 L) State) (initial : IssueLog registry) :
    OracleComp (unifSpec + SignSpec BLSScalar G1 L) (State × IssueLog registry) :=
  (simulateQ (routeImpl registry domain) p).run initial

/-- Each typed credential request incurs at most one ordinary BBS signing query. -/
theorem route_signBudget (domain : BLSScalar) (p : OracleComp (unifSpec + IssueSpec Id G1 L) State)
    (initial : IssueLog registry) (b : Nat) (budget : IsQueryBoundP p (fun t => t.isRight = true) b) :
    IsQueryBoundP (route registry domain p initial) (fun t => t.isRight = true) b := by
  refine IsQueryBoundP.simulateQ_run_StateT_of_step budget (fun t st => ?_) initial
  cases t with
  | inl n =>
    simp only [routeImpl, StateT.run_lift, Sum.isRight_inl, Bool.false_eq_true, ite_false]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun a _ => isQueryBoundP_pure _ _ 0)
  | inr request =>
    obtain ⟨owner, messages⟩ := request
    cases h : admit registry domain owner messages with
    | none =>
      simp only [routeImpl, h, StateT.run_pure, Sum.isRight_inr, ite_true]
      exact isQueryBoundP_pure _ _ 1
    | some entry =>
      simp only [routeImpl, h, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, Sum.isRight_inr, ite_true]
      refine isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) ?_
      intro reply _
      cases reply <;> simp [StateT.run_modify]

variable (I : Issuer BLSScalar G1 L) (k : I.K)

/-- The original issuer oracle answers an admitted typed request with its
ordinary signature, extending both logs if it succeeds. -/
theorem route_query_credential (domain : BLSScalar) (owner : Id) (messages : Fin L → BLSScalar)
    (typed : IssueLog registry) (full : List (Fin L → BLSScalar)) :
    (simulateQ (signImpl I k) (route registry domain
      ((unifSpec + IssueSpec Id G1 L).query (.inr (owner, messages))) typed)).run full =
      match admit registry domain owner messages with
      | none => pure ((none, typed), full)
      | some entry =>
        match I.sign k entry.record.messages with
        | none => pure ((none, typed), full)
        | some sig => pure ((some sig, entry :: typed), entry.record.messages :: full) := by
  cases h : admit registry domain owner messages with
  | none => simp [route, routeImpl, h]
  | some entry =>
    cases hs : I.sign k entry.record.messages <;>
      simp [route, routeImpl, h, signImpl, hs, StateT.run_lift, StateT.run_modify]

/-- Any enrolled owner whose admitted vector the issuer signs receives that
signature, and the same vector enters both successful issuance logs. -/
theorem route_query_credential_success (owner : Id) (messages : Fin L → BLSScalar) (sig : G1 × BLSScalar)
    (typed : IssueLog registry) (full : List (Fin L → BLSScalar))
    (hl : matchesIssuedDeviceValues registry.deviceIndex (registry.enrollment owner).issuedLimbs messages = true)
    (hs : I.sign k (signedMessages registry owner messages) = some sig) :
    ∃ entry : RegisteredPresentationIssuance registry, entry.owner = owner ∧
      (simulateQ (signImpl I k) (route registry (I.dom (I.pk k))
        ((unifSpec + IssueSpec Id G1 L).query (.inr (owner, messages))) typed)).run full =
      pure ((some sig, entry :: typed), signedMessages registry owner messages :: full) := by
  obtain ⟨entry, ha, ho, _, hm⟩ := admit_some registry (I.dom (I.pk k)) owner messages hl
  exact ⟨entry, ho, by simp only [route_query_credential, ha, hm, hs]⟩

private theorem route_bind {A B : Type} (domain : BLSScalar)
    (p : OracleComp (unifSpec + IssueSpec Id G1 L) A)
    (next : A → OracleComp (unifSpec + IssueSpec Id G1 L) B)
    (typed : IssueLog registry) (full : List (Fin L → BLSScalar)) :
    (simulateQ (signImpl I k) (route registry domain (p >>= next) typed)).run full =
      (simulateQ (signImpl I k) (route registry domain p typed)).run full >>= fun z =>
        (simulateQ (signImpl I k) (route registry domain (next z.1.1) z.1.2)).run z.2 := by
  simp only [route, simulateQ_bind, StateT.run_bind]

/-- Running a typed caller through the real issuer preserves equality of the
full vector log with the projection of the metadata. Every new row has the
actual issuer domain and a successful signature at the real signing key. -/
theorem route_supported (p : OracleComp (unifSpec + IssueSpec Id G1 L) State)
    (typed : IssueLog registry) (full : List (Fin L → BLSScalar))
    (halign : full = messagesLog registry typed)
    (hinitial : ∀ entry ∈ typed,
      entry.record.domain = I.dom (I.pk k) ∧ (I.sign k entry.record.messages).isSome)
    (out : (State × IssueLog registry) × List (Fin L → BLSScalar))
    (hout : out ∈ support ((simulateQ (signImpl I k) (route registry (I.dom (I.pk k)) p typed)).run full)) :
    out.2 = messagesLog registry out.1.2 ∧
      ∀ entry ∈ out.1.2, entry.record.domain = I.dom (I.pk k) ∧ (I.sign k entry.record.messages).isSome := by
  induction p using OracleComp.inductionOn generalizing typed full with
  | pure a =>
    simp only [route, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    subst out
    exact ⟨halign, hinitial⟩
  | query_bind t next ih =>
    rw [route_bind, mem_support_bind_iff] at hout
    obtain ⟨middle, hmiddle, hout⟩ := hout
    have hvalid : middle.2 = messagesLog registry middle.1.2 ∧
        ∀ entry ∈ middle.1.2, entry.record.domain = I.dom (I.pk k) ∧ (I.sign k entry.record.messages).isSome := by
      cases t with
      | inl n =>
        simp only [route, simulateQ_spec_query, routeImpl, StateT.run_lift, simulateQ_bind,
          signImpl, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmiddle
        obtain ⟨_, ⟨coin, _, rfl⟩, rfl⟩ := hmiddle
        exact ⟨halign, hinitial⟩
      | inr request =>
        obtain ⟨owner, messages⟩ := request
        rw [route_query_credential] at hmiddle
        cases ha : admit registry (I.dom (I.pk k)) owner messages with
        | none =>
          simp only [ha, support_pure, Set.mem_singleton_iff] at hmiddle
          subst middle
          exact ⟨halign, hinitial⟩
        | some entry =>
          cases hs : I.sign k entry.record.messages with
          | none =>
            simp only [ha, hs, support_pure, Set.mem_singleton_iff] at hmiddle
            subst middle
            exact ⟨halign, hinitial⟩
          | some sig =>
            simp only [ha, hs, support_pure, Set.mem_singleton_iff] at hmiddle
            subst middle
            refine ⟨congrArg (entry.record.messages :: ·) halign, ?_⟩
            intro value hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact ⟨(admit_sound registry (I.dom (I.pk k)) owner messages value ha).2.1, by simp only [hs, Option.isSome_some]⟩
            · exact hinitial value hv
    exact ih middle.1.1 middle.1.2 middle.2 hvalid.1 hvalid.2 hout

/-- Run actual pre-issuance against the issuer's signing key. The BBS oracle
log and typed log are generated together and never supplied by the caller. -/
def runIssuance (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK) :
    ProbComp ((State × IssueLog registry) × List (Fin L → BLSScalar)) :=
  (simulateQ (signImpl I k) (route registry (I.dom (I.pk k)) (pre (I.pk k) registry.publicKey) [])).run []

theorem runIssuance_supported (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (out : (State × IssueLog registry) × List (Fin L → BLSScalar))
    (hout : out ∈ support (runIssuance registry I k pre)) :
    out.2 = messagesLog registry out.1.2 ∧
      ∀ entry ∈ out.1.2, entry.record.domain = I.dom (I.pk k) ∧ (I.sign k entry.record.messages).isSome :=
  route_supported registry I k _ [] [] rfl (by simp) out hout

variable {Nonce : Type} [SampleableType Nonce]

/-- Draw the presentation nonce after all issuance queries. The continuation
receives its old state and the nonce; issuer metadata remains game state. -/
noncomputable def preNonceDraw (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK) :
    ProbComp ((State × IssueLog registry) × Nonce) := do
  let (z, _) ← runIssuance registry I k pre
  let nonce ← $ᵗ Nonce
  pure (z, nonce)

/-- The retained metadata in the nonce game contains only real issuances,
under the exact domain from the public key. -/
theorem preNonceDraw_supported (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (out : (State × IssueLog registry) × Nonce)
    (hout : out ∈ support (preNonceDraw registry I k pre)) :
    ∀ entry ∈ out.1.2, entry.record.domain = I.dom (I.pk k) ∧ (I.sign k entry.record.messages).isSome := by
  simp only [preNonceDraw, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
  obtain ⟨⟨issued, full⟩, hissued, nonce, _, rfl⟩ := hout
  exact (runIssuance_supported registry I k pre (issued, full) hissued).2

/-- Forgetting the metadata gives precisely the log of the ordinary BBS
oracle experiment, followed by the same uniform presentation nonce. -/
theorem preNonceDraw_flatten_eq (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK) :
    (fun z => ((z.1.1, messagesLog registry z.1.2), z.2)) <$>
      (preNonceDraw registry I k pre : ProbComp ((State × IssueLog registry) × Nonce)) = (do
      let z ← (simulateQ (signImpl I k) (Prod.fst <$>
        route registry (I.dom (I.pk k)) (pre (I.pk k) registry.publicKey) [])).run []
      let nonce ← $ᵗ Nonce
      pure (z, nonce)) := by
  simp only [preNonceDraw, map_bind, map_pure, simulateQ_map, StateT.run_map, bind_map_left]
  apply OracleComp.bind_congr_of_forall_mem_support _
  rintro ⟨⟨st, typed⟩, full⟩ hout
  rw [(runIssuance_supported registry I k pre ((st, typed), full) hout).1]

/-- Route the real enrollment policy inside the caller of the unrestricted
issuer. The zero-length outer policy admits every routed call and its log is
exactly the complete successful multi-enrollment log. -/
theorem preNonceDraw_flatten_eq_standard (Q : P256Point)
    (pre : Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK) :
    (fun z => ((z.1.1, messagesLog registry z.1.2), z.2)) <$>
      (preNonceDraw registry I k pre : ProbComp ((State × IssueLog registry) × Nonce)) =
        CanonicalFourSlot.preNonceDraw I k Q (Fin.elim0 : Fin 0 → Fin L) []
          (fun pk _ => Prod.fst <$> route registry (I.dom pk) (pre pk registry.publicKey) []) := by
  have unrestricted : singleEnrollmentSignImpl I k (Fin.elim0 : Fin 0 → Fin L) [] = signImpl I k := by
    funext request
    cases request with
    | inl n => rfl
    | inr messages => simp [singleEnrollmentSignImpl, matchesIssuedDeviceValues]
  rw [preNonceDraw_flatten_eq]
  simp only [CanonicalFourSlot.preNonceDraw, unrestricted]

section ChosenTarget

/-- Bob may supply any other valid nonidentity P-256 point. -/
abbrev OtherDeviceKey (Q : P256Point) := {candidate : P256Point // candidate ≠ 0 ∧ candidate ≠ Q}

/-- The `none` entry is Alice's enrollment. All other nonidentity keys are
eligible with their canonical device limbs and a non-Alice signed selector. -/
def chosenTargetRegistry (Q : P256Point) (alice : DeviceEnrollment width Q)
    (widthValid : width = 64 ∨ width = 96 ∨ width = 128)
    (selectorIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, selectorIndex ≠ deviceIndex j) :
    PresentationEnrollmentRegistry (Option (OtherDeviceKey Q)) L width limbs where
  selectorIndex := selectorIndex
  selector
    | none => 0
    | some _ => 1
  deviceIndex := deviceIndex
  selector_separate := separate
  publicKey
    | none => Q
    | some key => key.val
  enrollment
    | none => alice
    | some key => canonicalDeviceEnrollment width widthValid key.val key.property.1

theorem chosenTargetRegistry_separates (Q : P256Point) (alice : DeviceEnrollment width Q)
    (widthValid : width = 64 ∨ width = 96 ∨ width = 128)
    (selectorIndex : Fin L) (deviceIndex : Fin limbs → Fin L)
    (separate : ∀ j, selectorIndex ≠ deviceIndex j) :
    (chosenTargetRegistry Q alice widthValid selectorIndex deviceIndex separate).Separates none := by
  intro owner howner
  cases owner with
  | none => rfl
  | some key => exact (one_ne_zero howner).elim

end ChosenTarget

end DeviceBinding.MultiEnrollmentPreNonce

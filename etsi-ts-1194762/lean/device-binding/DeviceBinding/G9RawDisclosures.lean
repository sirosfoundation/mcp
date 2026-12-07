-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalFourUnforge
import DeviceBinding.G9BbsPort

/-! # Original disclosures and issuer domain in the four-slot ROM game -/

namespace DeviceBinding.CanonicalFourSlot

open AcceptedTranscript OracleComp OracleSpec Socket

/-- The selected schema provides the type independently of the raw word. -/
def RegisteredIssuerPolicy.rawDisclosed {L : Nat} (policy : RegisteredIssuerPolicy L)
    (index : Fin L) (word : Octets) : RawIssuerMessage :=
  match policy.kind index with
  | .octets => .octets (bytes word)
  | .scalar => .scalar (bytes word)

open Classical in
/-- The same encoding is used by the verifier's scalar reader and by issuance. -/
noncomputable def RegisteredIssuerPolicy.readDisclosed {L : Nat} (policy : RegisteredIssuerPolicy L) :
    DisclosureScalarMap L := fun i word =>
  let raw := policy.rawDisclosed i word
  if raw.fits (policy.kind i) then some (policy.encode raw) else none

/-- Every logged raw vector passed the same registered policy and received a
    signature. Phase 1 starts with an empty random-oracle cache and signing log. -/
theorem RegisteredIssuerPolicy.phase1_successful {L : Nat} {G H Chal State : Type}
    [DecidableEq H] [SampleableType Chal] (policy : RegisteredIssuerPolicy L)
    (I : Issuer BLSScalar G L) (key : I.K)
    (first : OracleComp (Phase1Spec H Chal BLSScalar G RawIssuerMessage L) State) (q₁ : Nat)
    (budget : IsQueryBoundP first (· matches .inl (.inr _)) q₁)
    (z : State × Cache H Chal × List (Fin L → RawIssuerMessage))
    (hz : z ∈ support ((simulateQ (phase1Impl (policy.issue I key)) first).run (fun _ => none, []))) :
    ∀ vector ∈ z.2.2, ∃ sig, policy.admits vector ∧ I.sign key (fun i => policy.encode (vector i)) = some sig := by
  have supported := (phase1_inv (policy.issue I key) first q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp budget)
    (fun _ => none) [] [] (by simp) z hz).2
  intro vector hv
  have signature := (supported vector hv).resolve_left (by simp)
  cases hs : policy.issue I key vector with
  | none => simp [hs] at signature
  | some sig => exact ⟨sig, (policy.issue_some I key vector sig).mp hs⟩

end DeviceBinding.CanonicalFourSlot

namespace DeviceBinding.AcceptedTranscript.G9

open Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

private def encodeIndexed {L : Nat} (policy : RegisteredIssuerPolicy L)
    (entry : Fin L × RawIssuerMessage) : Fin L × BLSScalar :=
  (entry.1, policy.encode entry.2)

private def rawAt {L : Nat} (policy : RegisteredIssuerPolicy L) (entry : Fin L × Octets) :
    Fin L × RawIssuerMessage := (entry.1, policy.rawDisclosed entry.1 entry.2)

private theorem disclosureMapM_eq {L : Nat} (policy : RegisteredIssuerPolicy L)
    (raw : List (Fin L × Octets)) (typed : List (Fin L × BLSScalar))
    (h : raw.mapM (fun (i, word) => (fun scalar => (i, scalar)) <$> policy.readDisclosed i word) = some typed) :
    typed = raw.map (encodeIndexed policy ∘ rawAt policy) ∧
      ∀ entry ∈ raw.map (rawAt policy), entry.2.fits (policy.kind entry.1) := by
  induction raw generalizing typed with
  | nil => exact ⟨by simpa using h.symm, by simp⟩
  | cons front back ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, hOne, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, hTail, h⟩ := Option.bind_eq_some_iff.mp h
    have aCorrect : a = encodeIndexed policy (rawAt policy front) ∧
        (rawAt policy front).2.fits (policy.kind (rawAt policy front).1) := by
      rcases front with ⟨i, word⟩
      unfold RegisteredIssuerPolicy.readDisclosed at hOne
      dsimp only at hOne
      split at hOne <;> simp_all [rawAt, encodeIndexed]
    refine ⟨?_, ?_⟩
    · rw [← Option.some.inj h, aCorrect.1, (ih tail hTail).1]
      rfl
    · intro entry hm
      rcases List.mem_cons.mp hm with rfl | later
      · exact aCorrect.2
      · exact (ih tail hTail).2 entry later

variable {limbs coreCount L : Nat} (base : BbsEphRequest limbs coreCount L)
variable {Out GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (original : Out → Σ n : ByteArray, BbsEphOutput (atNonce base n))
variable (width : ∀ o, (original o).1.size ≤ 64)
variable (policy : RegisteredIssuerPolicy L)

/-- The disclosures use the original selected credential's bytes and signed
    positions. The iteration order is the native verifier's ascending order. -/
def runtimeRawDisclosed (o : Out) : List (Fin L × RawIssuerMessage) :=
  let raw := (base.scope.disclosureIndexes.zip (original o).2.retained.credential.disclosed).map (rawAt policy)
  (List.finRange L).filterMap fun i => raw.find? (fun entry => entry.1 == i)

/-- The original public disclosures recover the exact scalar list used by
    CD-10. No injectivity of the OCTETS map is needed for this readback. -/
theorem runtimeRawDisclosed_matches
    (checkedMap : base.disclosures = policy.readDisclosed) (o : Out) :
    bbsSocketDisclosures L ((original o).2.bbs.statement) =
      (runtimeRawDisclosed base original policy o).map (encodeIndexed policy) := by
  have read := (original o).2.retained.credentialMatch.disclosureMapRead
  change (base.scope.disclosureIndexes.zip (original o).2.retained.credential.disclosed).mapM _ = _ at read
  have readChecked : (base.scope.disclosureIndexes.zip (original o).2.retained.credential.disclosed).mapM
      (fun (i, word) => (fun scalar => (i, scalar)) <$> policy.readDisclosed i word) =
      some (original o).2.retained.credentialMatch.disclosures := by
    rw [← checkedMap]
    exact read
  have indexed := (disclosureMapM_eq policy _ _ readChecked).1
  obtain ⟨_, _, _, _, _, _, _, _, _, table, _, _⟩ := readBbsVerifierInput_original (original o).2.bbsRead
  unfold bbsSocketDisclosures runtimeRawDisclosed
  rw [table, indexed, List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  rw [Agm.getD_lt _ _ _ (by simp), List.getElem_ofFn]
  let raw := (base.scope.disclosureIndexes.zip (original o).2.retained.credential.disclosed).map (rawAt policy)
  have filterLaw : (raw.map (encodeIndexed policy)).find? (fun entry => entry.1 == i) =
      (raw.find? (fun entry => entry.1 == i)).map (encodeIndexed policy) := List.find?_map
  have mapLaw : (base.scope.disclosureIndexes.zip (original o).2.retained.credential.disclosed).map
      (encodeIndexed policy ∘ rawAt policy) = raw.map (encodeIndexed policy) := List.map_map.symm
  have foundLaw := (congrArg (List.find? (fun entry : Fin L × BLSScalar => entry.1 == i)) mapLaw).trans filterLaw
  refine (congrArg (fun reply : Option (Fin L × BLSScalar) =>
    (reply.map Prod.snd).map (fun value => (i, value))) foundLaw).trans ?_
  change (((raw.find? (fun entry => entry.1 == i)).map (encodeIndexed policy)).map Prod.snd).map
    (fun value => (i, value)) = (raw.find? (fun entry => entry.1 == i)).map (encodeIndexed policy)
  cases hf : raw.find? (fun entry => entry.1 == i) with
  | none => rfl
  | some raw =>
    have found := List.find?_some hf
    have same : raw.1 = i := beq_iff_eq.mp found
    simp [encodeIndexed, same]

/-- An accepted disclosure has the same registered kind and canonical
    scalar format as any signed message at that position. -/
theorem runtimeRawDisclosed_fits (checkedMap : base.disclosures = policy.readDisclosed) (o : Out)
    (entry : Fin L × RawIssuerMessage) (h : entry ∈ runtimeRawDisclosed base original policy o) :
    entry.2.fits (policy.kind entry.1) := by
  have read := (original o).2.retained.credentialMatch.disclosureMapRead
  change (base.scope.disclosureIndexes.zip (original o).2.retained.credential.disclosed).mapM
    (fun (i, word) => (fun scalar => (i, scalar)) <$> base.disclosures i word) = _ at read
  rw [checkedMap] at read
  obtain ⟨i, _, found⟩ := List.mem_filterMap.mp h
  exact (disclosureMapM_eq policy _ _ read).2 entry (List.mem_of_find?_eq_some found)

variable {K : Type}
variable (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)

local notation "V" => runtimeBbsVerifierPort base pairing bp2 original width
local notation "C" => runtimeBbsCorePort base pairing bp2 original width keyGen key sign issuer point nondegenerate

/-- The same independent key, header and generators determine domain for
    both the configured issuer and each successfully retained BBS input. -/
theorem runtimeBbsCore_domain (o : Out) : (C).domain ((V).statement o) = issuer.domain := by
  let out := (original o).2
  change out.bbs.statement.domain = issuer.domain
  let extracted := out.configuredPublicKey bp2
  have hPoint : extracted.point = issuer.point := point.symm
  exact congrArg ConfiguredBbsPublicKey.domain (ConfiguredBbsPublicKey.eq_iff_point.mpr hPoint)

/-- Discharge the socket's scalar/raw disclosure correspondence on the real port. -/
theorem runtimeBbsCore_disclosed (checkedMap : base.disclosures = policy.readDisclosed) (o : Out) :
    (C).disclosed ((V).statement o) =
      (runtimeRawDisclosed base original policy o).map (fun jv => (jv.1, policy.encode jv.2)) := by
  let r := atNonce base (original o).1
  let s := BbsPortStatement.ofNative L coreCount (original o).2.bbs.statement
  change bbsSocketDisclosures L (s.native r.bbsPortRequest) = _
  rw [(readBbsVerifierInput_fitsPort (original o).2.bbsRead).2]
  exact runtimeRawDisclosed_matches base original policy checkedMap o

end DeviceBinding.AcceptedTranscript.G9

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudget
import DeviceBinding.AnonymousCollisionOriginal
import DeviceBinding.NonceFamilyRawReadback

/-! # Charging the prefix addresses which identify a verifier nonce -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec ENNReal SharedShaReplay SharedShaXmd Socket
open SharedShaReplay.AuxiliaryCommon AcceptedTranscript CanonicalFourSlot

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem fixedPublic_support {A : Type} (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp MixedPublicReads A) :
    support (fixedPublic sha shake P) ⊆ support P := by
  intro out reached
  induction P using OracleComp.inductionOn with
  | pure _ => simpa [fixedPublic, fixedMixedShake] using reached
  | query_bind q cont ih =>
    rw [fixedPublic_bind, mem_support_bind_iff] at reached
    rw [mem_support_bind_iff]
    obtain ⟨r, _, next⟩ := reached
    exact ⟨r, by simp, ih r next⟩

private theorem fixedPublic_coins {A : Type} (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : ProbComp A) :
    fixedPublic sha shake (liftComp P MixedPublicReads) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind, fixedPublic_bind, liftComp_query]
    exact bind_congr fun r => ih r

variable {Nonce : Type}

def PrefixNonceHit (fits : PrefixHashRead → Nonce → Prop) (reads : List PrefixHashRead)
    (nonce : Nonce) : Prop :=
  ∃ read ∈ reads, fits read nonce

/-- Every fixed raw address which admits at most one nonce contributes at
most one nonce point mass, even if the matching witness is selected later. -/
theorem prefixNonceHit_le (draw : ProbComp Nonce) (fits : PrefixHashRead → Nonce → Prop)
    (unique : ∀ read n m, fits read n → fits read m → n = m) (ν : ℝ≥0∞)
    (point : ∀ n, Pr{let x ← draw}[x = n] ≤ ν) (reads : List PrefixHashRead) :
    Pr{let n ← draw}[PrefixNonceHit fits reads n] ≤ (reads.length : ℝ≥0∞) * ν := by
  induction reads with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    exact (prEvent_eq_zero_of_forall_not _ _ (by simp [PrefixNonceHit])).le
  | cons read reads ih =>
    have one : Pr{let n ← draw}[fits read n] ≤ ν := by
      by_cases existsNonce : ∃ n, fits read n
      · obtain ⟨n, hn⟩ := existsNonce
        exact (prEvent_mono _ _ (fun x => x = n) (fun x hx => unique read x n hx hn)).trans (point n)
      · exact (prEvent_eq_zero_of_forall_not _ _ (fun n h => existsNonce ⟨n, h⟩)).trans_le zero_le
    refine (prEvent_mono _ _ (fun n => fits read n ∨ PrefixNonceHit fits reads n) (fun n hn => ?_)).trans ?_
    · obtain ⟨k, hk, hfit⟩ := hn
      rcases List.mem_cons.mp hk with rfl | inTail
      · exact Or.inl hfit
      · exact Or.inr ⟨k, inTail, hfit⟩
    · refine (prEvent_or_le _ _ _).trans ((add_le_add one ih).trans_eq ?_)
      simp [add_mul, add_comm]

/-- An exact BBS first-block preimage identifies the registered nonce, even
when the disclosed table and randomized announcements are selected later. -/
def bbsB0FitsNonce {limbs N L : Nat} (base : BbsEphRequest limbs N L)
    (read : PrefixHashRead) (nonce : AnnexVerifierNonce) : Prop :=
  match read with
  | .sha address _ => ∃ (s : BbsPortStatement L N) (a : BbsPortFirst N),
      address = b0Key (bbsPortPayload
        (configuredBbsPortRequest base.layout nonce.val base.scope base.generators base.pedersen) s a) bbsTag
  | .shake _ _ => False

theorem bbsB0FitsNonce_unique {limbs N L : Nat} (base : BbsEphRequest limbs N L)
    (read : PrefixHashRead) (nonce other : AnnexVerifierNonce)
    (h : bbsB0FitsNonce base read nonce) (h' : bbsB0FitsNonce base read other) : nonce = other := by
  cases read with
  | shake _ _ => exact False.elim h
  | sha address _ =>
    obtain ⟨s, a, hs⟩ := h
    obtain ⟨t, b, ht⟩ := h'
    have same := b0Key_injective bbsTag (hs.symm.trans ht)
    have headers := (bbsPortPayload_inj_headers _ _ base.width same).2.2
    change framePresentationHeader (octets nonce.val) base.scope.context =
      framePresentationHeader (octets other.val) base.scope.context at headers
    have length (n : AnnexVerifierNonce) : (octets n.val).length < 256 ^ 4 :=
      (octets_length_byteArray _).trans_lt (n.property.2.trans_lt (by decide))
    have sameNonce := (framePresentationHeader_inj (length nonce) (length other) headers).1
    exact Subtype.ext (by simpa only [bytes_octets] using congrArg bytes sameNonce)

/-- The accepted signing message is a raw SHA address with a separately
decoded nonce field. The digest value is irrelevant to this first charge. -/
def deviceMessageFitsNonce (read : PrefixHashRead) (nonce : AnnexVerifierNonce) : Prop :=
  match read with
  | .sha address _ => ∃ fields : MessageFields,
      readMessageFields address = some fields ∧ bytes fields.nonce = nonce.val
  | .shake _ _ => False

theorem deviceMessageFitsNonce_unique (read : PrefixHashRead) (nonce other : AnnexVerifierNonce)
    (h : deviceMessageFitsNonce read nonce) (h' : deviceMessageFitsNonce read other) : nonce = other := by
  cases read with
  | shake _ _ => exact False.elim h
  | sha address _ =>
    obtain ⟨fields, decoded, hn⟩ := h
    obtain ⟨otherFields, decoded', hn'⟩ := h'
    have same := Option.some.inj (decoded.symm.trans decoded')
    exact Subtype.ext (hn.symm.trans ((congrArg (fun m => bytes m.nonce) same).trans hn'))

theorem originalMessageFitsNonce {limbs N L : Nat} {base : BbsEphRequest limbs N L}
    (nonce : AnnexVerifierNonce) (sameNonce : base.nonce = nonce.val)
    (o : BbsEphOutput base) (reply : BindingDigest) :
    deviceMessageFitsNonce (.sha (signingTarget (bbsEphDevicePort base) o).message reply) nonce := by
  obtain ⟨eph, _, frame⟩ := o.originalMessageFrame
  exact ⟨_, readMessageFields_frame frame, by simp [annexDeviceMessageFields, bytes_octets, sameNonce]⟩

variable {honest controlled L width limbs : Nat} {G1 State : Type} [SampleableType Nonce]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)

omit [SampleableType Nonce] in
private theorem originalAfterNonce_nonce (s : BeforeNonce schema I.K G1 State honest controlled)
    (nonce : Nonce) {orig : Original schema I.PK Nonce G1 honest controlled}
    (reached : orig ∈ support (originalAfterNonce I schema profile read wallet s nonce)) :
    orig.nonce = nonce := by
  simp only [originalAfterNonce, mem_support_bind_iff] at reached
  obtain ⟨⟨presentation, logs⟩, _, view, _, reached⟩ := reached
  cases view with
  | none =>
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at reached
    rw [reached]
  | some view =>
    simp only [pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
    obtain ⟨digest, _, rfl⟩ := reached
    rfl

/-- The original's post-nonce wallet and verifier may be fully adaptive.
The pin event at a nonce-identifying address is bounded by the actual
controlled-key and issuance query allowances times the nonce point mass. -/
theorem prefixRecordedOriginal_nonceHit_le (qKeys qIssue : Nat)
    (keyBudget : ∀ keys, IsQueryBoundP (chooseControlled keys) prefixHashQuery qKeys)
    (issueBudget : ∀ pk keys, IsQueryBoundP (pre pk keys) issuePrefixHashQuery qIssue)
    (fits : PrefixHashRead → Nonce → Prop)
    (unique : ∀ address n m, fits address n → fits address m → n = m)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let u ← $ᵗ Nonce}[u = n] ≤ ν) :
    Pr{let out ← runMixedPublic
        (prefixRecordedOriginal I schema chooseControlled pre profile read wallet) (fun _ => none)}[
      ∃ orig, out.1 = some orig ∧ PrefixNonceHit fits out.2 orig.nonce] ≤
      ((qKeys + qIssue : Nat) : ℝ≥0∞) * ν := by
  apply runMixedPublic_le_of_fixedPublic
  intro sha shake
  unfold prefixRecordedOriginal
  rw [fixedPublic_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨_ | s, reads⟩ reachable
  · simp [fixedPublic, fixedMixedShake]
  · have size := beforeNonce_record_length I schema chooseControlled pre qKeys qIssue keyBudget issueBudget
      (fixedPublic_support sha shake _ reachable)
    have h := prefixNonceHit_le ($ᵗ Nonce) fits unique ν point reads
    simp only [fixedPublic_bind, fixedPublic_coins]
    refine (prEvent_bind_le_prEvent_of_support _ _ (PrefixNonceHit fits reads) _ ?_).trans
      (h.trans (mul_le_mul' (Nat.cast_le.mpr size) le_rfl))
    intro nonce _ notHit
    apply le_antisymm _ bot_le
    apply prEvent_bind_le_of_forall_le_of_support
    intro orig seen
    have actual := originalAfterNonce_nonce I schema profile read wallet s nonce
      (fixedPublic_support sha shake _ seen)
    simp [fixedPublic, fixedMixedShake, actual, notHit]

end DeviceBinding.AnonymousEnrollment

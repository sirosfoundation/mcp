-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2DeviceContext

/-! # Public size bounds for honest registered device and presentation frames -/

namespace DeviceBinding.AcceptedTranscript.G2

open SharedBitLocalPrivacy

set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000

variable {limbs coreCount L k : Nat}
variable {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pm : PolynomialPseudonymPortConfig coreCount k}
variable (ctx : RegisteredFrameContext base date pm)

private theorem mapM_option_length {A B : Type} (f : A → Option B) (xs : List A) {ys : List B}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst ys
    rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    obtain ⟨b, _, hrem⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, he⟩ := Option.bind_eq_some_iff.mp hrem
    cases he
    exact congrArg (· + 1) (ih ht)

private theorem sum_bounded {A : Type} (xs : List A) (f : A → Nat) (width : Nat)
    (bounded : ∀ x ∈ xs, f x ≤ width) : (xs.map f).sum ≤ xs.length * width := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (bounded a List.mem_cons_self)
      (ih fun x hx => bounded x (List.mem_cons_of_mem _ hx))).trans_eq (Nat.add_comm ..)

private theorem soleCredential : ∃ c, ctx.request.credentials = [c] := by
  rcases h : ctx.request.credentials with _ | ⟨c, rest⟩
  · have := ctx.oneCredential
    rw [h] at this
    cases this
  · have hLen := ctx.oneCredential
    rw [h, List.length_cons] at hLen
    have hZero : rest.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hZero]
    exact ⟨c, rfl⟩

private theorem credential_widths : base.scope.issuerKey.length = 96 ∧ base.scope.issuerSchema.length = 32 ∧
    ctx.disclosedBytes.length ≤ 64 := by
  obtain ⟨c, hc⟩ := soleCredential ctx
  have hw := ctx.registration.widths
  unfold AnnexPresentationRequest.checkWidths at hw
  obtain ⟨_, entries⟩ := Bool.and_eq_true_iff.mp hw
  have hAll := List.all_eq_true.mp (Bool.and_eq_true_iff.mp entries).1 c (by simp [hc])
  obtain ⟨issuer, schema, disclosed⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hAll).1
  have hIssuer := ctx.registration.issuer
  rw [ctx.registration.credential, ctx.credentialIndex, hc] at hIssuer
  have hSchema := ctx.schema
  rw [hc] at hSchema
  have hCounts := ctx.registration.disclosureCounts
  rw [hc, ← ctx.count] at hCounts
  have issuer' : c.issuerKey = base.scope.issuerKey := Option.some.inj hIssuer
  have schema' : c.schemaDigest = base.scope.issuerSchema := Option.some.inj hSchema
  have count' : c.disclosures.length = ctx.disclosedBytes.length := by simpa using hCounts
  exact ⟨issuer' ▸ issuer, schema' ▸ schema, count' ▸ disclosed⟩

private theorem core_frame_length_le (points : Fin coreCount → BlsG1) (coreWidth : coreCount ≤ L) :
    (frameCredential (ctx.credentialFields points)).length ≤ 2 ^ 20 := by
  obtain ⟨issuer, schema, disclosed⟩ := credential_widths ctx
  have hDisclosed : ctx.disclosed.length = ctx.disclosedBytes.length := by
    have h := mapM_option_length _ _ ctx.disclosureRead
    rwa [List.length_zip, ← ctx.indexCount, min_self] at h
  have hIndexes : ((List.ofFn base.layout.layout.indexes).flatMap (fun i => frameUint 2 i.val)).length = coreCount * 2 := by
    rw [flatMap_fixedLength (fun i : Fin L => frameUint 2 i.val) (fun i => frameUint_length 2 i.val),
      List.length_ofFn]
  have width := base.width
  rw [frameCredential_length]
  simp only [RegisteredFrameContext.credentialFields, issuer, frameCredentialHeader_length, schema,
    frameDisclosures_length, hDisclosed, hIndexes, frameBbsPointWords_length]
  omega

include base in
private theorem registered_limbs_le : limbs ≤ 8 := by
  rw [base.layout.deviceAttribute.limbCount]
  rcases base.layout.deviceAttribute.bitsAllowed with h | h | h <;> rw [h] <;> decide

private theorem sum_bound {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys) : xs.sum ≤ ys.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.add_le_add h ih

private theorem fixed_eph_width_bound (tom transfers : Nat) (hTom : tom ≤ 264) (hTransfers : transfers ≤ 5664) :
    ([4, 32, 33, tom, transfers, 297, 256, 396, 384, 2, 942 * 128] : List Nat).sum ≤ 2 ^ 20 := by
  have hw : List.Forall₂ (· ≤ ·) [4, 32, 33, tom, transfers, 297, 256, 396, 384, 2, 942 * 128]
      [4, 32, 33, 264, 5664, 297, 256, 396, 384, 2, 942 * 128] :=
    .cons (Nat.le_refl _) (.cons (Nat.le_refl _) (.cons (Nat.le_refl _) (.cons hTom (.cons hTransfers
      (.cons (Nat.le_refl _) (.cons (Nat.le_refl _) (.cons (Nat.le_refl _) (.cons (Nat.le_refl _)
        (.cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil))))))))))
  refine (sum_bound hw).trans ?_
  change (127908 : Nat) ≤ 1048576
  norm_num

private theorem eph_length_le {eph : EPHProofFrame limbs base.transfer.reps}
    (fits : eph.Fits base.transfer) (valid : base.transfer.Valid) :
    (octets (eph.encode base.transfer)).length ≤ 2 ^ 20 := by
  have hLimbs := registered_limbs_le (base := base)
  have hResponse := valid.responseBitsMax
  have hZ : (base.transfer.bx + base.transfer.bc + base.transfer.bf + 7) / 8 ≤ 32 := by omega
  have hTransfers := Nat.mul_le_mul (Nat.add_le_add_left hZ 145) (Nat.mul_le_mul hLimbs valid.repsMax)
  rw [fits.encode_length]
  exact fixed_eph_width_bound _ _ (Nat.mul_le_mul_left 33 hLimbs) hTransfers

/-- The selected raw disclosure bytes are the sole variable-length inputs to the
presentation that are not already checked or fixed by the registered layout. -/
theorem RegisteredFrameContext.presentation_frameBounds
    (words : BbsProofWords (L - ctx.disclosedBytes.length) coreCount)
    (challenge : BLSScalar) (digits : Fin date.digitCount → BlsG1 × BLSScalar × BLSScalar × BLSScalar)
    (nym : BlsG1) (proof : Pseudonym.Proof BLSScalar k) (eph : EPHProofFrame limbs base.transfer.reps)
    (disclosureWidth : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096)
    (coreWidth : coreCount ≤ L) (valid : base.transfer.Valid) (fits : eph.Fits base.transfer) :
    RegisteredFrameBounds ctx words (frameDateRangeProof challenge digits)
      (framePolynomialPseudonymProof nym proof) (octets (eph.encode base.transfer)) := by
  let dateWords := frameDateRangeProof challenge digits
  let pmWords := framePolynomialPseudonymProof nym proof
  let ephWords := octets (eph.encode base.transfer)
  have dateBound : dateWords.length ≤ 2 ^ 20 := by
    change (frameDateRangeProof challenge digits).length ≤ _
    rw [frameDateRangeProof_length]
    have := date.digitCount_le
    omega
  have pmBound : pmWords.length ≤ 2 ^ 20 := by
    change (framePolynomialPseudonymProof nym proof).length ≤ _
    rw [framePolynomialPseudonymProof_length]
    have := pm.countBound
    omega
  have ephBound : ephWords.length ≤ 2 ^ 20 := eph_length_le fits valid
  have credBound := core_frame_length_le ctx words.commitments coreWidth
  have contextBound := ctx.request.context_length_le ctx.registration.widths
  have hCount := (credential_widths ctx).2.2
  have bbsWidth : words.frame.length ≤ 2 ^ 14 := by
    rw [words.frame_length]
    have := base.width
    omega
  have pluginWidths : ∀ row ∈ ctx.pluginRows dateWords pmWords ephWords, row.fitsFrame := by
    intro row hr
    obtain ⟨entry, hEntry, rfl⟩ := List.mem_map.mp hr
    refine ⟨(ctx.request.pluginWidths ctx.registration.widths hEntry).1, ?_⟩
    change (ite _ dateWords (ite _ pmWords ephWords)).length ≤ 2 ^ 20
    split
    · exact dateBound
    · split
      · exact pmBound
      · exact ephBound
  refine ⟨contextBound.trans_lt (by norm_num), credBound.trans_lt (by norm_num), ?_,
    ⟨hCount.trans_lt (by norm_num), disclosureWidth, bbsWidth⟩, pluginWidths⟩
  rw [RegisteredFrameContext.presentation, bytes_size_octets]
  change (frameAnnexPresentation ⟨[⟨ctx.disclosedBytes, words.frame⟩], ctx.pluginRows dateWords pmWords ephWords⟩).length ≤ _
  rw [frameAnnexPresentation_single_length]
  have hDisclosed := sum_bounded ctx.disclosedBytes (fun value => 4 + value.length) 4100 fun value h => by
    have := disclosureWidth value h
    omega
  have hPlugins := sum_bounded (ctx.pluginRows dateWords pmWords ephWords)
    (fun entry => 5 + entry.id.length + entry.proof.length) (69 + 2 ^ 20) fun entry h => by
      have := pluginWidths entry h
      unfold PresentationPlugin.fitsFrame at this
      omega
  have hPluginCount : (ctx.pluginRows dateWords pmWords ephWords).length = 3 := by
    simp only [RegisteredFrameContext.pluginRows, List.length_map, ctx.threePlugins]
  rw [hPluginCount] at hPlugins
  dsimp only
  omega

/-- Every salt and canonical Tom vector at the registered device width produces
its nonempty signing message. The envelope uses the actual selected core points. -/
theorem RegisteredFrameContext.deviceMessage_present (points : Fin coreCount → BlsG1) (coreWidth : coreCount ≤ L)
    (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt) :
    ∃ message, frameDeviceMessage (ctx.deviceMessageFields points T salt) = some message ∧ 0 < message.size := by
  have cred := core_frame_length_le ctx points coreWidth
  have contextBound := ctx.request.context_length_le ctx.registration.widths
  have hEnvelope : (ctx.envelope points).length ≤ 127 + 2 ^ 20 + 2 ^ 20 := by
    rw [RegisteredFrameContext.envelope, RegisteredFrameContext.outer, frameEnvelope_single_length]
    omega
  have hIndex := (List.getElem?_eq_some_iff.mp ctx.registration.entryAt).choose
  have hAt := List.mem_of_getElem? ctx.registration.entryAt
  obtain ⟨_, hAttr, hParams⟩ := ctx.request.pluginWidths ctx.registration.widths hAt
  rw [ctx.registration.attributeMatches] at hAttr
  rw [ctx.registration.params] at hParams
  have hNonce := (ctx.request.checkWidths_bounds ctx.registration.widths).2.1
  have hT := frameTomPointWords_length T
  have hLimbs := registered_limbs_le (base := base)
  apply frameDeviceMessage_of_lengths
  · change base.layout.pluginIndex < _
    rw [ctx.threePlugins] at hIndex
    omega
  · simp only [RegisteredFrameContext.deviceMessageFields, hT]
    change 116 + 11 + (octets base.layout.attributeName).length + (octets base.layout.params).length +
      (ctx.envelope points).length + limbs * 33 < _
    omega
  · change (octets ctx.request.nonce).length < _
    rw [octets_length_byteArray]
    omega
  · exact frameUint_length 32 salt.val

/-- The configured message function may use the total form of the canonical
framer. Its fallback is unreachable under the registered public bounds. -/
theorem RegisteredFrameContext.deviceMessage_configured (points : Fin coreCount → BlsG1)
    (coreWidth : coreCount ≤ L) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt) (message : ByteArray)
    (configured : message = (frameDeviceMessage (ctx.deviceMessageFields points T salt)).getD ByteArray.empty) :
    frameDeviceMessage (ctx.deviceMessageFields points T salt) = some message ∧ 0 < message.size := by
  obtain ⟨encoded, framed, hSize⟩ := ctx.deviceMessage_present points coreWidth T salt
  rw [configured, framed]
  exact ⟨rfl, hSize⟩

/-- The registered EPH frame is available from the bounds, with the same
nonempty signed message and the exact returned announcement point rows. -/
def RegisteredFrameContext.deviceFrame_of_public_bounds (points : Fin coreCount → BlsG1)
    (coreWidth : coreCount ≤ L) (salt : DeviceSignatureSalt)
    (first : DeviceAnnouncements BlsG1 TomPoint limbs base.transfer.reps)
    (response : DeviceResponses limbs base.transfer.reps) (message : ByteArray)
    (fits : (frameDeviceProof salt first response).Fits base.transfer) (hK : first.noncePoint ≠ 0)
    (configured : message =
      (frameDeviceMessage (ctx.deviceMessageFields points first.tom salt)).getD ByteArray.empty) :
    RegisteredDeviceFrame ctx points (frameDeviceProof salt first response) :=
  ctx.deviceFrame points salt first response message fits hK
    (ctx.deviceMessage_configured points coreWidth first.tom salt message configured).1

/-- With the prover's canonical context, framing returns the exact message it
used in the signing stage. -/
theorem RegisteredFrameContext.deviceContext_message_total (points : Fin coreCount → BlsG1)
    (cap sets : Nat) (digest : ByteArray → BindingDigest) (coreWidth : coreCount ≤ L)
    (T : Fin (ctx.deviceContext points cap sets digest).stmt.commitments.length → TomPoint)
    (salt : DeviceSignatureSalt) :
    frameDeviceMessage (ctx.deviceMessageFields points
      (T ∘ Fin.cast (ctx.deviceContext_length points cap sets digest).symm) salt) =
      some ((ctx.deviceContext points cap sets digest).message T salt) ∧
      0 < ((ctx.deviceContext points cap sets digest).message T salt).size :=
  ctx.deviceMessage_configured points coreWidth _ salt _ rfl

end DeviceBinding.AcceptedTranscript.G2

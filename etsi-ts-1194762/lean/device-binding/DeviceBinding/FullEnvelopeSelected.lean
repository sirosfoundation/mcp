-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FullEnvelopeFraming
import DeviceBinding.BbsWireShape
import DeviceBinding.AnnexRequestRegistration

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 1500000

/-- An accepted source view lists only committed signed positions. That
membership suffices to construct the concrete registered layout. -/
theorem requestLayout_of_committed {limbs coreCount L : Nat} (indexes : Fin coreCount → Fin L)
    (signed : Fin limbs → Fin L) (committed : ∀ i, signed i ∈ List.ofFn indexes) :
    ∃ layout, requestLayout indexes signed = some layout := by
  unfold requestLayout
  split
  · exact ⟨_,rfl⟩
  · rename_i missing
    exfalso
    apply missing
    intro i
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (committed i)
    change ((List.finRange coreCount).find? fun p => decide (indexes p = signed i)).isSome
    exact List.find?_isSome.mpr ⟨j,List.mem_finRange j,decide_eq_true hj⟩

/-- The selected registered reader uses one row of the issuer configuration
that supplies the whole envelope. The vectors retain their request order. -/
structure FullEnvelopeRegisteredScope {limbs coreCount L : Nat} (r : BbsEphRequest limbs coreCount L)
    (configs : List FullEnvelopeCredentialConfig) where
  disclosureCounts : configs.map (·.disclosedIndexes.length) = r.scope.disclosureCounts
  config : FullEnvelopeCredentialConfig
  selectedAt : configs[r.layout.credentialIndex]? = some config
  width : config.schemaWidth = L
  issuer : config.issuerKey = r.scope.issuerKey
  schema : config.issuerSchema = r.scope.issuerSchema
  disclosed : config.disclosedIndexes = r.scope.disclosureIndexes.map Fin.val
  committed : config.committedIndexes = (List.ofFn r.layout.layout.indexes).map Fin.val

private theorem mapM_disclosure_zip {I W F : Type} (lookup : I → W → Option F)
    (indices : List I) (words : List W) (values : List F)
    (wordCount : words.length = indices.length) (valueCount : values.length = indices.length)
    (atWord : ∀ i w s, ((i,w),s) ∈ (indices.zip words).zip values → lookup i w = some s) :
    (indices.zip words).mapM (fun (i,w) => (fun s => (i,s)) <$> lookup i w) = some (indices.zip values) := by
  induction indices generalizing words values with
  | nil => rfl
  | cons i indices ih =>
    cases words with
    | nil => simp at wordCount
    | cons w words =>
      cases values with
      | nil => simp at valueCount
      | cons s values =>
        have hit := atWord i w s List.mem_cons_self
        have tail := ih words values (Nat.succ.inj wordCount) (Nat.succ.inj valueCount)
          (fun i w s mem => atWord i w s (List.mem_cons_of_mem _ mem))
        simp only [List.zip_cons_cons,List.mapM_cons,hit,Option.bind_eq_bind,Option.bind_some,tail]
        rfl

private theorem zip_projections {A B : Type} (pairs : List (A × B)) :
    (pairs.map Prod.fst).zip (pairs.map Prod.snd) = pairs := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih => simp [ih]

/-- Checked envelopes already supply the registered order and separation
needed by the concrete BBS proof-shape theorem. -/
theorem FullEnvelopeRegisteredScope.indexShape {limbs coreCount L : Nat} {r : BbsEphRequest limbs coreCount L}
    {configs : List FullEnvelopeCredentialConfig} (scope : FullEnvelopeRegisteredScope r configs)
    (valid : scope.config.check = true) :
    ((List.ofFn r.layout.layout.indexes).map Fin.val).Pairwise (· < ·) ∧
      ∀ i, r.layout.layout.indexes i ∉ r.scope.disclosureIndexes := by
  obtain ⟨fields,each⟩ := Bool.and_eq_true_iff.mp valid
  refine ⟨scope.committed ▸ (of_decide_eq_true fields).2.2,?_⟩
  intro i disclosed
  let j := r.layout.layout.indexes i
  have committed : j.val ∈ scope.config.committedIndexes := by
    rw [scope.committed]
    exact List.mem_map.mpr ⟨j,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
  have dis : j.val ∈ scope.config.disclosedIndexes := by
    rw [scope.disclosed]
    exact List.mem_map.mpr ⟨j,disclosed,rfl⟩
  have checked := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each _ committed)).2
  simp [dis] at checked

/-- Prepare the selected canonical native BBS fields from the actual full
built envelope. Registration fixes the plugin and selected row. The map
premise refers only to the per-output scalar values at disclosed words. -/
theorem fullEnvelope_canonicalSelectedReadback {limbs coreCount L : Nat}
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    (registration : AnnexRequestRegistration base request) {configs : List FullEnvelopeCredentialConfig}
    (scope : FullEnvelopeRegisteredScope registration.native configs)
    {input : ByteArray} {mapped : List (List Nat)} {envelope : Octets} {parsed : PresentationReadback}
    {credential : PresentationCredential} {values : List Nat}
    (built : buildFullEnvelope registration.native.scope.context configs registration.native.scope.pluginIds input mapped =
      some envelope)
    (raw : fullEnvelopePresentation configs registration.native.scope.pluginIds input = some parsed)
    (selected : parsed.credentials[registration.native.layout.credentialIndex]? = some credential)
    (scalars : mapped[registration.native.layout.credentialIndex]? = some values)
    (issuer : readBlsIssuerKey (bytes registration.native.scope.issuerKey) = some registration.native.issuer)
    (mapRead : ∀ i w s, ((i,w),s) ∈ (registration.native.scope.disclosureIndexes.zip credential.disclosed).zip
        (values.map fun x : Nat => (Nat.cast x : BLSScalar)) → registration.native.disclosures i w = some s) :
    ∃ readback : CanonicalSelectedBbsReadback registration.native envelope input,
      readback.presentation = parsed ∧ readback.credential = credential ∧
      readback.disclosures = registration.native.scope.disclosureIndexes.zip (values.map fun x : Nat => (Nat.cast x : BLSScalar)) ∧
      scope.config.check = true := by
  let r := registration.native
  obtain ⟨parsed',rows,hRaw,_,_,pluginIds,_,hRows,_,_,_,hEnvelope,atRow⟩ := buildFullEnvelope_readback built
  have hp := Option.some.inj (hRaw.symm.trans raw)
  subst parsed'
  have index : r.layout.credentialIndex < configs.length := by
    by_contra hn
    have hConfig := scope.selectedAt
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hConfig
    cases hConfig
  have rowIndex : r.layout.credentialIndex < rows.length := hRows ▸ index
  let row := rows[r.layout.credentialIndex]
  have hr : rows[r.layout.credentialIndex]? = some row := List.getElem?_eq_getElem rowIndex
  obtain ⟨origin,readSelected⟩ := atRow _ _ _ _ row scope.selectedAt selected scalars hr
  have pluginAt : (parsed.plugins.map PresentationPlugin.id)[r.layout.pluginIndex]? =
      some (octets "ecdsa-pop/1".toUTF8) := by
    rw [pluginIds,show r.scope.pluginIds = request.plugins.map (·.id) from registration.pluginIds.symm,
      List.getElem?_map]
    change (request.plugins[base.layout.pluginIndex]?).map (·.id) = _
    rw [registration.entryAt,Option.map_some,registration.deviceId]
  rw [List.getElem?_map] at pluginAt
  obtain ⟨plugin,pluginAt,pluginID⟩ := Option.map_eq_some_iff.mp pluginAt
  have readPresentation : readAnnexPresentation r.scope.disclosureCounts r.scope.pluginIds input = some parsed := by
    simpa only [fullEnvelopePresentation,scope.disclosureCounts] using raw
  have issuerBytes := (readBlsIssuerKey_checked issuer).1
  have issuerEncoding : r.scope.issuerKey = octets (encodeBlsG2Point r.issuer.val) := by
    change registration.native.scope.issuerKey = _
    rw [issuerBytes]
    simp [octets,bytes]
  obtain ⟨_,cfg,_,width,key,schema,indexes,commits⟩ := scope
  rcases cfg with ⟨schemaWidth,issuerKey,issuerSchema,disclosedIndexes,committedIndexes⟩
  dsimp only at width key schema indexes commits
  subst schemaWidth
  have hCount : credential.disclosed.length = r.scope.disclosureIndexes.length := by
    simpa only [indexes,List.length_map] using origin.disclosureCount
  have valuesCount : values.length = r.scope.disclosureIndexes.length := by
    simpa only [indexes,List.length_map] using origin.mappedCount
  have coreCountEq : committedIndexes.length = coreCount := by rw [commits,List.length_map,List.length_ofFn]
  obtain ⟨pairs,pairIndexes,pairScalars,_,_,readDisclosed⟩ := origin.disclosed
  have positions : pairs.map Prod.fst = r.scope.disclosureIndexes := by
    apply (List.map_inj_right (fun a b : Fin L => @Fin.ext L a b)).mp
    simpa only [List.map_map,Function.comp_def,indexes] using pairIndexes
  have pairValues := congrArg (List.map (fun x : Nat => (x : BLSScalar))) pairScalars
  simp only [List.map_map,Function.comp_def,ZMod.natCast_zmod_val] at pairValues
  have zip : r.scope.disclosureIndexes.zip (values.map fun x : Nat => (Nat.cast x : BLSScalar)) = pairs := by
    rw [← positions,← pairValues,zip_projections]
  have readMap := mapM_disclosure_zip r.disclosures r.scope.disclosureIndexes credential.disclosed
    (values.map fun x : Nat => (Nat.cast x : BLSScalar)) hCount (by simpa only [List.length_map] using valuesCount) mapRead
  rw [zip] at readMap
  have hCommitments : readBbsCommitmentBytes L credential.disclosed.length coreCount credential.bbsProof =
      some row.core.points := by
    have check := origin.originalCommitments
    dsimp only at check
    simpa only [coreCountEq] using check
  obtain ⟨words,hWords,hPoints⟩ := Option.map_eq_some_iff.mp hCommitments
  obtain ⟨canonical,frame⟩ := readBbsProofWords_canonical hWords
  have dimensions : credential.disclosed.length ≤ L ∧ coreCount ≤ L-credential.disclosed.length := by
    unfold readBbsProofWords at hWords
    dsimp only at hWords
    split at hWords
    · cases hWords
    next dims => exact ⟨by omega,by omega⟩
  have commitFrame : row.core.committed = (List.ofFn r.layout.layout.indexes).flatMap (fun i => frameUint 2 i.val) := by
    rw [origin.committed]
    change committedIndexes.flatMap (frameUint 2) = _
    rw [commits,List.flatMap_map]
  refine ⟨⟨parsed,credential,plugin,⟨r.scope.context,row⟩,readPresentation,selected,pluginAt,pluginID,readSelected,
    rfl,origin.issuer.trans key,issuerEncoding,(readBlsIssuerKey_checked issuer).2.1,origin.header.trans ?_,
    commitFrame,pairs,hCount,readMap,readDisclosed,dimensions.1,dimensions.2,words,frame.symm,canonical,hPoints,
    ⟨r.scope.context,rows.map frameCredential⟩,hEnvelope⟩,rfl,rfl,zip.symm,origin.configured⟩
  exact congrArg (frameCredentialHeader L) schema

end DeviceBinding.AcceptedTranscript

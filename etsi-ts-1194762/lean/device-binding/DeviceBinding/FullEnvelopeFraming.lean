-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedPresentation

namespace DeviceBinding.AcceptedTranscript
open Socket

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Registered fields for one credential in A.7.1.8 envelope order. The
issuer and encoded schema come from registration, and the index vectors
come from the request and original schema. -/
structure FullEnvelopeCredentialConfig where
  schemaWidth : Nat
  issuerKey : Octets
  issuerSchema : Octets
  disclosedIndexes : List Nat
  committedIndexes : List Nat

def FullEnvelopeCredentialConfig.check (cfg : FullEnvelopeCredentialConfig) : Bool :=
  decide (cfg.schemaWidth ≤ 128 ∧ cfg.issuerKey.length = 96 ∧ cfg.committedIndexes.Pairwise (· < ·)) &&
    cfg.committedIndexes.all (fun i => decide (i < cfg.schemaWidth) && !cfg.disclosedIndexes.contains i)

private def indexedDisclosures (width : Nat) : List Nat → List Nat → Option (List (Fin width × BLSScalar))
  | [], [] => some []
  | index :: indexes, value :: values => do
    if h : index < width then
      if value < blsOrder then
        let rest ← indexedDisclosures width indexes values
        pure ((⟨index,h⟩,(value : BLSScalar)) :: rest)
      else none
    else none
  | _, _ => none

private theorem indexedDisclosures_exact {width : Nat} {indexes values : List Nat}
    {pairs : List (Fin width × BLSScalar)} (read : indexedDisclosures width indexes values = some pairs) :
    pairs.map (fun p => p.1.val) = indexes ∧ pairs.map (fun p => p.2.val) = values := by
  induction indexes generalizing values pairs with
  | nil =>
    cases values with
    | nil =>
      simp only [indexedDisclosures,Option.some.injEq] at read
      subst pairs
      simp
    | cons => cases read
  | cons i indexes ih =>
    cases values with
    | nil => simp [indexedDisclosures] at read
    | cons s values =>
      unfold indexedDisclosures at read
      split at read
      next hi =>
        split at read
        next hs =>
          obtain ⟨rest,hRest,hPairs⟩ := Option.bind_eq_some_iff.mp read
          cases Option.some.inj hPairs
          obtain ⟨hIndexes,hValues⟩ := ih hRest
          let _ : NeZero blsOrder := ⟨by decide⟩
          simp only [List.map_cons,hIndexes,hValues,ZMod.val_natCast,Nat.mod_eq_of_lt hs,and_self]
        next => cases read
      next => cases read

private theorem indexedDisclosures_of_pairs {width : Nat} (pairs : List (Fin width × BLSScalar)) :
    indexedDisclosures width (pairs.map (fun p => p.1.val)) (pairs.map (fun p => p.2.val)) = some pairs := by
  let _ : NeZero blsOrder := ⟨by decide⟩
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    have hi := pair.1.isLt
    have hs := ZMod.val_lt pair.2
    simp [indexedDisclosures,hi,hs,ih]

/-- Construct one A.7.1.8 credential frame. Mapped values at registered
disclosure positions and the original proof's commitment block are used
without re-serializing or substituting points. -/
def buildEnvelopeCredential (cfg : FullEnvelopeCredentialConfig) (credential : PresentationCredential)
    (mapped : List Nat) : Option CredentialReadback := do
  if cfg.check = false ∨ credential.disclosed.length ≠ cfg.disclosedIndexes.length then none else
  let pairs ← indexedDisclosures cfg.schemaWidth cfg.disclosedIndexes mapped
  if ¬ pairs.Pairwise (fun left right => left.1 < right.1) then none else
  let d ← readBbsCommitmentBytes cfg.schemaWidth credential.disclosed.length cfg.committedIndexes.length credential.bbsProof
  let row : CredentialReadback := ⟨cfg.issuerKey,frameCredentialHeader cfg.schemaWidth cfg.issuerSchema,
    frameDisclosures pairs,⟨cfg.schemaWidth,cfg.committedIndexes.flatMap (frameUint 2),d⟩⟩
  if (frameCredential row).length < 256 ^ 4 then some row else none

/-- All registered, supplied and derived fields exposed by a successful
credential frame, with an exact inverse through the existing reader. -/
structure FullEnvelopeCredentialOrigin (cfg : FullEnvelopeCredentialConfig) (credential : PresentationCredential)
    (mapped : List Nat) (row : CredentialReadback) : Prop where
  configured : cfg.check = true
  disclosureCount : credential.disclosed.length = cfg.disclosedIndexes.length
  mappedCount : mapped.length = cfg.disclosedIndexes.length
  issuer : row.issuerPk = cfg.issuerKey
  header : row.header = frameCredentialHeader cfg.schemaWidth cfg.issuerSchema
  width : row.core.schemaWidth = cfg.schemaWidth
  disclosed : ∃ pairs : List (Fin cfg.schemaWidth × BLSScalar),
    pairs.map (fun p => p.1.val) = cfg.disclosedIndexes ∧ pairs.map (fun p => p.2.val) = mapped ∧
    pairs.Pairwise (fun left right => left.1 < right.1) ∧
    row.disclosed = frameDisclosures pairs ∧ readDisclosures cfg.schemaWidth row.disclosed = some pairs
  committed : row.core.committed = cfg.committedIndexes.flatMap (frameUint 2)
  originalCommitments :
    readBbsCommitmentBytes cfg.schemaWidth credential.disclosed.length cfg.committedIndexes.length credential.bbsProof =
      some row.core.points
  frameSize : (frameCredential row).length < 256 ^ 4
  readback : readCredentialFields (frameCredential row) = some row

theorem buildEnvelopeCredential_origin {cfg : FullEnvelopeCredentialConfig} {credential : PresentationCredential}
    {mapped : List Nat} {row : CredentialReadback} (read : buildEnvelopeCredential cfg credential mapped = some row) :
    FullEnvelopeCredentialOrigin cfg credential mapped row := by
  unfold buildEnvelopeCredential at read
  split at read
  · cases read
  · rename_i hShape
    have hCount : credential.disclosed.length = cfg.disclosedIndexes.length := by tauto
    have hCfg : cfg.check = true := Bool.eq_true_of_not_eq_false (fun h => hShape (Or.inl h))
    have hWidth : cfg.schemaWidth ≤ 128 := by
      have h := (Bool.and_eq_true_iff.mp hCfg).1
      exact (of_decide_eq_true h).1
    obtain ⟨pairs,hPairs,read⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at read
    split at read
    · cases read
    · rename_i hOrder
      obtain ⟨commitments,hCommitments,read⟩ := Option.bind_eq_some_iff.mp read
      split at read
      · rename_i hSize
        cases Option.some.inj read
        obtain ⟨hIndexes,hValues⟩ := indexedDisclosures_exact hPairs
        have hLen : mapped.length = cfg.disclosedIndexes.length := by
          have h1 := congrArg List.length hIndexes
          have h2 := congrArg List.length hValues
          simp only [List.length_map] at h1 h2
          exact h2.symm.trans h1
        have increasing := not_not.mp hOrder
        refine ⟨hCfg,hCount,hLen,rfl,rfl,rfl,?_,rfl,hCommitments,hSize,?_⟩
        · exact ⟨pairs,hIndexes,hValues,increasing,rfl,readDisclosures_frame _ (hWidth.trans (by decide)) increasing⟩
        · exact readCredentialFields_frame_of_length _ (hWidth.trans_lt (by decide)) hSize
      · cases read

theorem buildEnvelopeCredential_of_origin {cfg : FullEnvelopeCredentialConfig} {credential : PresentationCredential}
    {mapped : List Nat} {row : CredentialReadback} (origin : FullEnvelopeCredentialOrigin cfg credential mapped row) :
    buildEnvelopeCredential cfg credential mapped = some row := by
  obtain ⟨pairs,hIndexes,hValues,hOrder,hDisclosures,_⟩ := origin.disclosed
  have hPairs : indexedDisclosures cfg.schemaWidth cfg.disclosedIndexes mapped = some pairs :=
    hIndexes ▸ hValues ▸ indexedDisclosures_of_pairs pairs
  have fields : (⟨cfg.issuerKey,frameCredentialHeader cfg.schemaWidth cfg.issuerSchema,
      frameDisclosures pairs,⟨cfg.schemaWidth,cfg.committedIndexes.flatMap (frameUint 2),row.core.points⟩⟩ : CredentialReadback) = row := by
    cases row with
    | mk key header disclosure core =>
      cases core with
      | mk width committed points =>
        have hKey : key = cfg.issuerKey := origin.issuer
        have hHeader : header = frameCredentialHeader cfg.schemaWidth cfg.issuerSchema := origin.header
        have hWidth : width = cfg.schemaWidth := origin.width
        have hCommitted : committed = cfg.committedIndexes.flatMap (frameUint 2) := origin.committed
        have hDisclosure : disclosure = frameDisclosures pairs := hDisclosures
        subst key header width committed disclosure
        rfl
  have admissible : ¬ (cfg.check = false ∨ credential.disclosed.length ≠ cfg.disclosedIndexes.length) := by
    simp [origin.configured,origin.disclosureCount]
  simp only [buildEnvelopeCredential,ite_eq_right admissible,hPairs,Option.bind_eq_bind,Option.bind_some,hOrder,
    not_true_eq_false,ite_false,origin.originalCommitments,fields,ite_eq_left origin.frameSize]

private theorem frameDisclosures_zip {width : Nat} (pairs : List (Fin width × BLSScalar)) :
    frameDisclosures pairs = ((pairs.map (fun p => p.1.val)).zip (pairs.map (fun p => p.2.val))).flatMap
      (fun p => frameUint 2 p.1 ++ frameUint 32 p.2) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    change (frameUint 2 pair.1.val ++ frameUint 32 pair.2.val) ++ frameDisclosures pairs = _
    rw [ih]
    rfl

/-- The exact source `a7-disclosed-octets` serialization at the same aligned
indices and scalar values. -/
theorem FullEnvelopeCredentialOrigin.disclosed_bytes {cfg : FullEnvelopeCredentialConfig}
    {credential : PresentationCredential} {mapped : List Nat} {row : CredentialReadback}
    (origin : FullEnvelopeCredentialOrigin cfg credential mapped row) :
    row.disclosed = (cfg.disclosedIndexes.zip mapped).flatMap (fun p => frameUint 2 p.1 ++ frameUint 32 p.2) := by
  obtain ⟨pairs,indexes,values,_,encoded,_⟩ := origin.disclosed
  rw [encoded,frameDisclosures_zip,indexes,values]

private theorem canonicalCommitmentBlocks {chunks : List Octets} {points : List BlsG1}
    (read : chunks.mapM (fun word => readBlsG1 false (bytes word)) = some points) :
    points.flatMap serializeG1 = chunks.flatten := by
  induction chunks generalizing points with
  | nil =>
    simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at read
    subst points
    rfl
  | cons word words ih =>
    rw [List.mapM_cons] at read
    obtain ⟨point,hPoint,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rest,hRest,hPoints⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj hPoints
    have same : serializeG1 point = word := by
      rw [serializeG1,(readBlsG1_checked hPoint).1]
      simp [octets,bytes]
    simp only [List.flatMap_cons,List.flatten_cons,same,ih hRest]

/-- The retained commitment block is the ordered canonical serialization
of the same proof commitments, as in ACL2 `a7-d-octets`. -/
theorem FullEnvelopeCredentialOrigin.commitment_frame {cfg : FullEnvelopeCredentialConfig}
    {credential : PresentationCredential} {mapped : List Nat} {row : CredentialReadback}
    (origin : FullEnvelopeCredentialOrigin cfg credential mapped row) :
    ∃ points : Fin cfg.committedIndexes.length → BlsG1,
      readVector (fun word => readBlsG1 false (bytes word)) 48 cfg.committedIndexes.length row.core.points = some points ∧
      row.core.points = frameBbsPointWords points := by
  obtain ⟨_,_,_,_,points,_,_,hRead⟩ := readBbsCommitmentBytes_exact origin.originalCommitments
  obtain ⟨chunks,_,original,_,hChunks⟩ := readVector_provenance hRead
  exact ⟨points,hRead,original.symm.trans (canonicalCommitmentBlocks hChunks).symm⟩

/-- The three vectors are consumed together. Surplus credentials, missing
rows, and unsolicited mapped rows all reject. -/
def buildEnvelopeCredentials : List FullEnvelopeCredentialConfig → List PresentationCredential → List (List Nat) →
    Option (List CredentialReadback)
  | [], [], [] => some []
  | cfg :: configs, credential :: credentials, mapped :: mappedRows => do
    let row ← buildEnvelopeCredential cfg credential mapped
    let rest ← buildEnvelopeCredentials configs credentials mappedRows
    pure (row :: rest)
  | _, _, _ => none

theorem buildEnvelopeCredentials_origin {configs : List FullEnvelopeCredentialConfig}
    {credentials : List PresentationCredential} {mapped : List (List Nat)} {rows : List CredentialReadback}
    (built : buildEnvelopeCredentials configs credentials mapped = some rows) :
    rows.length = configs.length ∧ rows.length = credentials.length ∧ rows.length = mapped.length ∧
      ∀ (i : Nat) cfg credential values row, configs[i]? = some cfg → credentials[i]? = some credential →
        mapped[i]? = some values → rows[i]? = some row → FullEnvelopeCredentialOrigin cfg credential values row := by
  induction configs generalizing credentials mapped rows with
  | nil =>
    cases credentials <;> cases mapped <;> simp [buildEnvelopeCredentials] at built
    subst rows
    simp
  | cons config configs ih =>
    cases credentials with
    | nil => simp [buildEnvelopeCredentials] at built
    | cons credential credentials =>
      cases mapped with
      | nil => simp [buildEnvelopeCredentials] at built
      | cons values mapped =>
        obtain ⟨head,hHead,built⟩ := Option.bind_eq_some_iff.mp built
        obtain ⟨tail,hTail,hRows⟩ := Option.bind_eq_some_iff.mp built
        cases Option.some.inj hRows
        obtain ⟨a,b,c,rest⟩ := ih hTail
        refine ⟨by simp [a],by simp [b],by simp [c],?_⟩
        intro i cfg cr ss row hc hp hs hr
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hc hp hs hr
          subst cfg cr ss row
          exact buildEnvelopeCredential_origin hHead
        | succ i =>
          simp only [List.getElem?_cons_succ] at hc hp hs hr
          exact rest i cfg cr ss row hc hp hs hr

/-- Per-credential source correspondences with equal lengths suffice for the
strict assembler. The premise is indexed by the original credential row. -/
theorem buildEnvelopeCredentials_of_origins {configs : List FullEnvelopeCredentialConfig}
    {credentials : List PresentationCredential} {mapped : List (List Nat)} {rows : List CredentialReadback}
    (credentialCount : credentials.length = configs.length) (mappedCount : mapped.length = configs.length)
    (rowCount : rows.length = configs.length)
    (origin : ∀ (i : Nat) cfg credential values row, configs[i]? = some cfg → credentials[i]? = some credential →
      mapped[i]? = some values → rows[i]? = some row → FullEnvelopeCredentialOrigin cfg credential values row) :
    buildEnvelopeCredentials configs credentials mapped = some rows := by
  induction configs generalizing credentials mapped rows with
  | nil =>
    have hc : credentials = [] := List.length_eq_zero_iff.mp credentialCount
    have hm : mapped = [] := List.length_eq_zero_iff.mp mappedCount
    have hr : rows = [] := List.length_eq_zero_iff.mp rowCount
    rw [hc,hm,hr]
    rfl
  | cons config configs ih =>
    cases credentials with
    | nil => simp at credentialCount
    | cons credential credentials =>
      cases mapped with
      | nil => simp at mappedCount
      | cons values mapped =>
        cases rows with
        | nil => simp at rowCount
        | cons row rows =>
          have head := buildEnvelopeCredential_of_origin (origin 0 config credential values row rfl rfl rfl rfl)
          have tail := ih (by simpa only [List.length_cons,Nat.succ.injEq] using credentialCount)
            (by simpa only [List.length_cons,Nat.succ.injEq] using mappedCount)
            (by simpa only [List.length_cons,Nat.succ.injEq] using rowCount)
            (fun i cfg cr values r hc hp hm hs => origin (i+1) cfg cr values r hc hp hm hs)
          simp only [buildEnvelopeCredentials,head,tail,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

private theorem envelopeRows_fit {configs : List FullEnvelopeCredentialConfig} {credentials : List PresentationCredential}
    {mapped : List (List Nat)} {rows : List CredentialReadback}
    (built : buildEnvelopeCredentials configs credentials mapped = some rows) :
    ∀ row ∈ rows, (frameCredential row).length < 256 ^ 4 := by
  induction configs generalizing credentials mapped rows with
  | nil => cases credentials <;> cases mapped <;> simp [buildEnvelopeCredentials] at built; subst rows; simp
  | cons cfg rest ih =>
    cases credentials with
    | nil => simp [buildEnvelopeCredentials] at built
    | cons credential credentials =>
      cases mapped with
      | nil => simp [buildEnvelopeCredentials] at built
      | cons values valuesRest =>
        obtain ⟨first,hFirst,built⟩ := Option.bind_eq_some_iff.mp built
        obtain ⟨tail,hTail,hRows⟩ := Option.bind_eq_some_iff.mp built
        cases Option.some.inj hRows
        intro row member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact (buildEnvelopeCredential_origin hFirst).frameSize
        · exact ih hTail row inTail

/-- Extract the untouched ordered credential and plugin wire records using the
registered disclosure counts and plugin identifiers. -/
def fullEnvelopePresentation (configs : List FullEnvelopeCredentialConfig) (pluginIds : List Octets)
    (presentation : ByteArray) : Option PresentationReadback :=
  readAnnexPresentation (configs.map (·.disclosedIndexes.length)) pluginIds presentation

/-- The input rows for the shared-table disclosure decorator. -/
def fullEnvelopePlan (configs : List FullEnvelopeCredentialConfig) (pluginIds : List Octets)
    (presentation : ByteArray) : Option (List (List ByteArray)) :=
  (fullEnvelopePresentation configs pluginIds presentation).map (fun parsed => parsed.credentials.map (fun c => c.disclosed.map bytes))

theorem fullEnvelopePlan_counts {configs : List FullEnvelopeCredentialConfig} {pluginIds : List Octets}
    {presentation : ByteArray} {plan : List (List ByteArray)} (read : fullEnvelopePlan configs pluginIds presentation = some plan) :
    plan.map List.length = configs.map (·.disclosedIndexes.length) := by
  obtain ⟨parsed,hParsed,hPlan⟩ := Option.map_eq_some_iff.mp read
  subst plan
  have counts := (readAnnexPresentation_exact hParsed).1
  simpa only [List.map_map,Function.comp_def,List.length_map] using counts

/-- The parsed disclosure plan never exceeds the registered count. A failed
parse may use the empty plan before the independent byte reader rejects. -/
theorem fullEnvelopePlan_count_le (configs : List FullEnvelopeCredentialConfig) (pluginIds : List Octets)
    (presentation : ByteArray) (bound : Nat) (registered : (configs.map (·.disclosedIndexes.length)).sum ≤ bound) :
    (((fullEnvelopePlan configs pluginIds presentation).getD []).map List.length).sum ≤ bound := by
  cases h : fullEnvelopePlan configs pluginIds presentation with
  | none => exact Nat.zero_le _
  | some plan => simpa only [Option.getD_some,fullEnvelopePlan_counts h] using registered

/-- Assemble the exact full envelope of A.7.1.8 from the original wire
presentation, the registered request context and credential configurations,
and the mapped scalars for all parsed credentials. -/
def buildFullEnvelope (context : Octets) (configs : List FullEnvelopeCredentialConfig) (pluginIds : List Octets)
    (presentation : ByteArray) (mapped : List (List Nat)) : Option Octets := do
  if context.length ≥ 256 ^ 4 ∨ configs.length > 8 then none else
  let parsed ← fullEnvelopePresentation configs pluginIds presentation
  let rows ← buildEnvelopeCredentials configs parsed.credentials mapped
  pure (frameEnvelope ⟨context,rows.map frameCredential⟩)

theorem buildFullEnvelope_of_origins {context : Octets} {configs : List FullEnvelopeCredentialConfig}
    {pluginIds : List Octets} {presentation : ByteArray} {mapped : List (List Nat)} {parsed : PresentationReadback}
    {rows : List CredentialReadback} (hContext : context.length < 256 ^ 4) (hCount : configs.length ≤ 8)
    (wire : fullEnvelopePresentation configs pluginIds presentation = some parsed)
    (mappedCount : mapped.length = configs.length) (rowCount : rows.length = configs.length)
    (origin : ∀ (i : Nat) cfg credential values row, configs[i]? = some cfg →
      parsed.credentials[i]? = some credential → mapped[i]? = some values → rows[i]? = some row →
      FullEnvelopeCredentialOrigin cfg credential values row) :
    buildFullEnvelope context configs pluginIds presentation mapped =
      some (frameEnvelope ⟨context,rows.map frameCredential⟩) := by
  have credentialCount : parsed.credentials.length = configs.length := by
    have h := congrArg List.length (readAnnexPresentation_exact wire).1
    simpa only [List.length_map] using h
  have built := buildEnvelopeCredentials_of_origins credentialCount mappedCount rowCount origin
  have hFit : ¬ (context.length ≥ 256 ^ 4 ∨ configs.length > 8) :=
    not_or.mpr ⟨Nat.not_le_of_lt hContext,Nat.not_lt_of_ge hCount⟩
  simp only [buildFullEnvelope,ite_eq_right hFit,wire,built,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

/-- The original wire re-encodes exactly. Every built row can be recovered
by the existing envelope reader at the same credential index. -/
theorem buildFullEnvelope_readback {context : Octets} {configs : List FullEnvelopeCredentialConfig} {pluginIds : List Octets}
    {presentation : ByteArray} {mapped : List (List Nat)} {envelope : Octets}
    (built : buildFullEnvelope context configs pluginIds presentation mapped = some envelope) :
    ∃ parsed rows,
      fullEnvelopePresentation configs pluginIds presentation = some parsed ∧
      frameAnnexPresentation parsed = octets presentation ∧
      parsed.credentials.map (·.disclosed.length) = configs.map (·.disclosedIndexes.length) ∧
      parsed.plugins.map PresentationPlugin.id = pluginIds ∧
      buildEnvelopeCredentials configs parsed.credentials mapped = some rows ∧
      rows.length = configs.length ∧ rows.length = parsed.credentials.length ∧ rows.length = mapped.length ∧
      envelope = frameEnvelope ⟨context,rows.map frameCredential⟩ ∧
      readEnvelope envelope = some ⟨context,rows.map frameCredential⟩ ∧
      ∀ (i : Nat) cfg credential values row, configs[i]? = some cfg → parsed.credentials[i]? = some credential →
        mapped[i]? = some values → rows[i]? = some row → FullEnvelopeCredentialOrigin cfg credential values row ∧
          readSelectedCredential i envelope = some ⟨context,row⟩ := by
  unfold buildFullEnvelope at built
  split at built
  · cases built
  · rename_i bounds
    have hContext : context.length < 256 ^ 4 := Nat.lt_of_not_ge (fun h => bounds (Or.inl h))
    have hCount : configs.length ≤ 8 := Nat.le_of_not_gt (fun h => bounds (Or.inr h))
    obtain ⟨parsed,hParsed,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨rows,hRows,hEnv⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj hEnv
    obtain ⟨a,b,c,origin⟩ := buildEnvelopeCredentials_origin hRows
    obtain ⟨hDisclosures,hIds,hWire⟩ := readAnnexPresentation_exact hParsed
    have read : readEnvelope (frameEnvelope ⟨context,rows.map frameCredential⟩) =
        some ⟨context,rows.map frameCredential⟩ := by
      apply readEnvelope_frame
      · simpa only [List.length_map,a] using hCount.trans_lt (by decide : 8 < 256)
      · exact hContext
      · intro entry hEntry
        obtain ⟨row,member,rfl⟩ := List.mem_map.mp hEntry
        exact envelopeRows_fit hRows row member
    refine ⟨parsed,rows,hParsed,hWire,hDisclosures,hIds,hRows,a,b,c,rfl,read,?_⟩
    intro i cfg credential values row hc hp hm hr
    have matched := origin i cfg credential values row hc hp hm hr
    have entry : (rows.map frameCredential)[i]? = some (frameCredential row) := by
      simp only [List.getElem?_map,hr,Option.map_some]
    exact ⟨matched,readSelectedCredential_frame entry read matched.readback⟩

end DeviceBinding.AcceptedTranscript

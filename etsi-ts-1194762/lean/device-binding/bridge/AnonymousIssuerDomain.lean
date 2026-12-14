-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousOriginalEvidence
import AnonymousEvidenceDomain
import DeviceBinding.AnonymousRegisteredKeyedDomains
import DeviceBinding.DomainSetupBudget

/-! The anonymous prefix uses the sampled public key's domain. The registered
parser uses the configured domain. The common record computes a domain on its
own current SHA table. Separate these facts before comparing the three. -/
namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves

set_option maxRecDepth 10000
set_option maxHeartbeats 600000
variable {L limbs N honest controlled : Nat} {base : BbsEphRequest limbs N L}
variable {template : AnnexPresentationRequest} {State Nonce K GT : Type}
variable [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

section Setup
variable [SampleableType Nonce] (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "Captured" => Option (Ctx × Nonce) × List PrefixHashRead
local notation "Stage" => (Captured × LocalShakeCache) × Logs honest

/-- In the ordinary game, recover the key draw before erasure. Every
successful issuance record and the selected prefix use that key's domain. -/
theorem anonymousSetup_sampledIssuer (keys : Fin honest → EnrollmentSecret)
    (st : Stage × SharedShaXmd.Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre keys (fun _ => []))
      (fun _ => none)))
    (ctx : Ctx) (n : Nonce) (prepared : st.1.1.1.1 = some (ctx,n)) :
    ∃ k ∈ support I.keyGen, ctx.issuerKey = I.pk k ∧ ctx.domain = I.dom (I.pk k) ∧
      ∀ row ∈ ctx.issued, row.record.domain = I.dom (I.pk k) := by
  let pub := honestPublicKey ∘ keys
  have raw : st.1 ∈ support (registeredSearchSetupRaw base I schema choose pre keys (fun _ => [])) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [runPublic] using seen)
  have ports : st.1.1 ∈ support (registeredPrefixPortsRecorded I schema choose pre (Nonce := Nonce) pub) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [registeredSearchSetupRaw, MultiUser.run] using raw)
  have stage : st.1.1.1 ∈ support (registeredSetupRecorded I schema choose pre (Nonce := Nonce) pub) :=
    reached_of_simulateQ _ _ (reached_of_simulateQ_run _ _ _ (reached_of_simulateQ _ _ ports))
  rw [registeredSetupRecorded, mem_support_bind_iff] at stage
  obtain ⟨⟨prepared',reads⟩,prefixSeen,after⟩ := stage
  have live : some ctx ∈ support (publicPrefix I schema choose pre pub) := by
    cases prepared' with
    | none =>
      simp only [support_pure, Set.mem_singleton_iff] at after
      have same := congrArg Prod.fst after
      rw [prepared] at same
      cases same
    | some prefixCtx =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at after
      obtain ⟨_,_,done⟩ := after
      have same := congrArg Prod.fst done
      rw [prepared] at same
      have equal : ctx = prefixCtx := (Prod.mk.inj (Option.some.inj same)).1
      subst prefixCtx
      rw [← recordPrefix_forget (publicPrefix I schema choose pre pub),support_map]
      exact ⟨(some ctx,reads),prefixSeen,rfl⟩
  rw [publicPrefix, mem_support_bind_iff] at live
  obtain ⟨ck,_,after⟩ := live
  cases hreg : register pub ck with
  | none => simp [hreg] at after
  | some registry =>
    simp only [hreg, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at after
    obtain ⟨key,keySeen,⟨state,issued⟩,issuedSeen,rfl⟩ := after
    exact ⟨key, mem_support_of_mem_support_liftComp MixedPublicReads _ _ keySeen, rfl, rfl,
      RegisteredIssuer.issueStep_domain I registry schema key
        (pre (I.pk key) registry.publicKey) [] (by simp) issuedSeen⟩

end Setup

section View
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Row" => LayoutRow base × WalletLog honest

/-- The selected parser's domain on the original wire is always the
configured scalar, independently of any cross-language evidence. -/
theorem anonymousOriginal_installedView (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    {p : Profile} {pk : I.PK} {nonce : ByteArray} {H : ByteArray → BindingDigest} {sh : ByteArray → Prefix128}
    {o : Row} (facts : OriginalRowReads base I v parsed req source p pk nonce H sh o)
    {acc : RetainedAcceptance BlsG1 L limbs} (accepted : o.1.original.accepted = some acc) :
    acc.view.domain = (domain : BLSScalar) := by
  let wire := o.1.original.wire
  rw [facts.original] at accepted
  unfold retainedReadAt encodedRegisteredReader registeredMode1Reader evalVerifierReads at accepted
  rw [simulateQ_map] at accepted
  change ((do
    let e ← evalVerifierReads H sh (source p pk nonce wire)
    let ⟨r,u⟩ ← readRegisteredBbsEphOutput base (req p pk nonce) e wire
    pure (canonicalAcceptedView (bbsEphDevicePort r.native) u u.bbs.statement.domain
      (r.native.layout.layout.indexes ∘ r.native.layout.layout.position))) : Option _).map _ = some acc at accepted
  cases hit : evalVerifierReads H sh (source p pk nonce wire) with
  | none => rw [hit] at accepted; cases accepted
  | some envelope =>
    rw [hit] at accepted
    change ((readRegisteredBbsEphOutput base (req p pk nonce) envelope wire).bind _).map _ = _ at accepted
    cases dispatch : readRegisteredBbsEphOutput base (req p pk nonce) envelope wire with
    | none => rw [dispatch] at accepted; cases accepted
    | some selected =>
      rcases selected with ⟨reg,out⟩
      rw [dispatch] at accepted
      rw [← Option.some.inj accepted]
      exact (out.configuredDomain_eq_iff _).mp installed

end View

section Checked
variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {p : Profile}
variable {binding : family.OriginalSourceBinding (profile := p) configs
  (primitives base family.pairing family.bp2 base.issuer)}
variable {bls : CommonEvidence.Value → Option BlsG1} {raw : DecoratedWire}
variable {H : ByteArray → BindingDigest} {sh : ByteArray → Prefix128}
variable {P : OracleComp VerifierReads (Option ByteArray)} {input : CommonEvidence.Input} {message : ByteArray}

local notation "I" => family.issuerModel
variable [SampleableType Nonce]
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : family.issuerModel.PK → (Owner honest controlled → PublicKey) →
  OracleComp (IssueClient honest controlled L BlsG1) State)
local notation "Ctx" => PublicPrefix schema family.issuerModel.PK BlsG1 State honest controlled
local notation "Captured" => Option (Ctx × Nonce) × List PrefixHashRead
local notation "Stage" => (Captured × LocalShakeCache) × Logs honest

/-- The ordinary common checker, before comparing the domain, identifies
the issuer sampled on this prefix with the registered key. No assumption
that all key draws agree with this key is needed. -/
theorem anonymousSetup_checkedIssuer
    (issuer : ConfiguredBbsPublicKey (base.issuerSetup family.bp2)) (point : issuer.point = base.issuer)
    (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (keys : Fin honest → EnrollmentSecret) (st : Stage × SharedShaXmd.Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre keys (fun _ => []))
      (fun _ => none)))
    (ctx : Ctx) (n : Nonce) (prepared : st.1.1.1.1 = some (ctx,n))
    (checked : CommonEvidence.check bls binding ctx.issuerKey n raw H sh P input = some message) :
    (∃ k ∈ support family.keyGen, ctx.issuerKey = family.issuerModel.pk k ∧ family.issuerModel.pk k = issuer) ∧
    ctx.issuerKey = issuer ∧ ctx.domain = (domain : BLSScalar) ∧
    ∀ row ∈ ctx.issued, row.record.domain = (domain : BLSScalar) := by
  obtain ⟨key,hkey,draw,assigned,issued⟩ :=
    anonymousSetup_sampledIssuer base I schema choose pre keys st seen ctx n prepared
  obtain ⟨original⟩ := (CommonEvidence.check_source checked).2.2
  have selected := configuredIssuer_of_sourceWire family n ctx.issuerKey original.issuerWire
  have same : ctx.issuerKey = issuer := selected.symm.trans (ConfiguredBbsPublicKey.eq_iff_point.mpr point.symm)
  have scalar : family.issuerModel.dom (family.issuerModel.pk key) = (domain : BLSScalar) := by
    rw [← draw, ← selected]
    exact ((family.fallback n).configuredDomain_eq_iff _).mp installed
  exact ⟨⟨key,hkey,draw,draw.symm.trans same⟩,same,assigned.trans scalar,
    fun row h => (issued row h).trans scalar⟩

end Checked

section SetupCells
open CommonEvidence

/-- Extending a finite setup table preserves the XMD result, including
the address selected by the XOR of its first two replies. -/
theorem sourceXmdWordAt_repliesMatch {setup retained : VerifierReadAlists}
    (shared : repliesMatch retained.sha setup.sha = true)
    {payload dst : ByteArray} {word : Nat}
    (read : sourceXmdWordAt setup payload dst = some word) :
    sourceXmdWordAt retained payload dst = some word := by
  let cell (t : VerifierReadAlists) (key : ByteArray) : Option Nat := do
    let row ← t.sha.lookup (octets key)
    if row.length = 32 then some (unsigned row) else none
  have kept (key : ByteArray) (value : Nat) (hit : cell setup key = some value) :
      cell retained key = some value := by
    obtain ⟨bytes,found,decode⟩ := Option.bind_eq_some_iff.mp hit
    exact Option.bind_eq_some_iff.mpr ⟨bytes,repliesMatch_sound shared _ _ found,decode⟩
  let read3 (t : VerifierReadAlists) : Option Nat := do
    let b0 ← cell t (b0Key payload dst)
    let b1 ← cell t (blockKey b0 1 dst)
    let b2 ← cell t (blockKey (b0 ^^^ b1) 2 dst)
    pure (b1 * 2^128 + b2 / 2^128)
  by_cases large : dst.size > 255
  · simp [sourceXmdWordAt,large] at read
  simp only [sourceXmdWordAt, ite_eq_right large] at read ⊢
  change read3 setup = some word at read
  change read3 retained = some word
  obtain ⟨b0,h0,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b1,h1,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨b2,h2,res⟩ := Option.bind_eq_some_iff.mp more
  exact Option.bind_eq_some_iff.mpr ⟨b0,kept _ _ h0,
    Option.bind_eq_some_iff.mpr ⟨b1,kept _ _ h1,
      Option.bind_eq_some_iff.mpr ⟨b2,kept _ _ h2,res⟩⟩⟩

/-- Provision from a fixed finite issuer transcript. Only the issuer
domain address needs to be interpreted by this transcript. -/
def issuerSetupScalar (base : BbsEphRequest limbs N L) (setup : VerifierReadAlists) : Option BLSScalar :=
  (sourceXmdWordAt setup (bytes (configuredDomainPayload base)) issuerDomainTag).map Nat.cast

variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {p : Profile}
variable {binding : family.OriginalSourceBinding (profile := p) configs
  (primitives base family.pairing family.bp2 base.issuer)}
variable {bls : Value → Option BlsG1} {raw : DecoratedWire}
variable {H : ByteArray → BindingDigest} {sh : ByteArray → Prefix128}
variable {P : OracleComp VerifierReads (Option ByteArray)} {input : Input} {message : ByteArray}
variable {pk : family.issuerModel.PK} {n : Nonce}

/-- The guarded check at the current accountability endpoint implies
the ordinary checker used to identify the sampled issuer above. -/
theorem anonymousGuard_ordinary {domain : Nat}
    (guarded : checkWithDomain bls binding pk n raw H sh P input domain = some message) :
    check bls binding pk n raw H sh P input = some message ∧ domain < blsOrder := by
  constructor
  · obtain ⟨target,ht,out⟩ := Option.bind_eq_some_iff.mp guarded
    split at out
    · rename_i pass
      cases Option.some.inj out
      obtain ⟨covered,projected⟩ := Bool.and_eq_true_iff.mp pass
      cases hp : project bls binding pk n raw H sh message input with
      | none => rw [hp] at projected; contradiction
      | some c => simp [check,ht,covered,hp]
    · contradiction
  · rw [(checkWithDomain_source guarded).1]
    exact Nat.mod_lt _ (by decide)

private theorem retainedScalar (base : BbsEphRequest limbs N L) (input : Input) :
    input.issuerDomain base = (input.tables.bind (issuerSetupScalar base)).map ZMod.val := by
  cases h : input.tables with
  | none => simp [Input.issuerDomain,h]
  | some joint =>
    cases xmd : sourceXmdWordAt joint (bytes (configuredDomainPayload base)) issuerDomainTag <;>
      simp [Input.issuerDomain,issuerSetupScalar,h,xmd,ZMod.val_natCast]

private theorem canonicalCheck_iff (domain : BLSScalar)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some domain)
    (checked : check bls binding pk n raw H sh P input = some message)
    (acquired : fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆
      verifierReadTrace H sh P) :
    checkWithDomain bls binding pk n raw H sh P input domain.val = some message ↔
      input.tables.bind (issuerSetupScalar base) = base.hashToScalar bbsDomainDst (configuredDomainPayload base) := by
  rw [installed]
  constructor
  · intro guarded
    have covered : input.covers (verifierReadAlists (verifierReadTrace H sh P)) = true := by
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp checked
      split at out
      · rename_i pass
        exact (Bool.and_eq_true_iff.mp pass).1
      · contradiction
    have retained := Input.covers_issuerDomain covered acquired
    rw [← (checkWithDomain_source guarded).1, retainedScalar] at retained
    obtain ⟨scalar,lookup,eq⟩ := Option.map_eq_some_iff.mp retained
    exact lookup.trans (congrArg some (ZMod.val_injective _ eq))
  · intro same
    apply checkWithDomain_of_retained checked acquired
    rw [retainedScalar,same]
    rfl

/-- Exact remaining condition on the current natural-number interface.
Besides the ordinary checker and a canonical domain, the retained XMD
word must denote the scalar returned at just the configured issuer frame. -/
theorem anonymousCheck_iff_retainedScalar (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (acquired : fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆
      verifierReadTrace H sh P) :
    checkWithDomain bls binding pk n raw H sh P input domain = some message ↔
      check bls binding pk n raw H sh P input = some message ∧ domain < blsOrder ∧
      input.tables.bind (issuerSetupScalar base) = base.hashToScalar bbsDomainDst (configuredDomainPayload base) := by
  constructor
  · intro guarded
    obtain ⟨checked,small⟩ := anonymousGuard_ordinary guarded
    refine ⟨checked,small,(canonicalCheck_iff (domain : BLSScalar) installed checked acquired).mp ?_⟩
    rwa [ZMod.val_natCast,Nat.mod_eq_of_lt small]
  · rintro ⟨checked,small,cells⟩
    have canonical := (canonicalCheck_iff (domain : BLSScalar) installed checked acquired).mpr cells
    rwa [ZMod.val_natCast,Nat.mod_eq_of_lt small] at canonical

/-- An ordinary checked export suffices if the three setup replies
are retained there and the original source actually used the XMD trace.
Take the canonical representative of the installed field element. -/
theorem anonymousCheck_of_setupCells
    (domain : BLSScalar)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some domain)
    (setup : VerifierReadAlists)
    (registered : issuerSetupScalar base setup = base.hashToScalar bbsDomainDst (configuredDomainPayload base))
    (checked : check bls binding pk n raw H sh P input = some message)
    (acquired : fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆
      verifierReadTrace H sh P)
    (shared : input.covers setup = true) :
    checkWithDomain bls binding pk n raw H sh P input domain.val = some message := by
  apply (canonicalCheck_iff domain installed checked acquired).mpr
  obtain ⟨word,read,scalar⟩ := Option.map_eq_some_iff.mp (registered.trans installed)
  obtain ⟨joint,tables,_⟩ := (check_source checked).2.1
  unfold Input.covers at shared
  rw [tables] at shared
  have kept := sourceXmdWordAt_repliesMatch (retained := joint) (setup := setup)
    (Bool.and_eq_true_iff.mp shared).1 read
  rw [installed, tables, Option.bind_some]
  exact Option.map_eq_some_iff.mpr ⟨word,kept,scalar⟩

/-- Installation alone is a field equation. Adding the order preserves
that equation but always fails the checker on natural-number domains. -/
theorem anonymousInstalled_alias (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar)) :
    base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some ((domain + blsOrder : Nat) : BLSScalar) ∧
    checkWithDomain bls binding pk n raw H sh P input (domain + blsOrder) ≠ some message := by
  constructor
  · simpa only [Nat.cast_add, ZMod.natCast_self, add_zero] using installed
  · intro equality
    exact (Nat.not_lt.mpr (Nat.le_add_left _ _)) (anonymousGuard_ordinary equality).2

end SetupCells

section Staged
variable {H : ByteArray → BindingDigest} {sh : ByteArray → Prefix128}

private theorem traceFirst {A B : Type} (P : OracleComp VerifierReads A)
    (next : A → OracleComp VerifierReads B) :
    verifierReadTrace H sh P ⊆ verifierReadTrace H sh (P >>= next) := by
  intro q h
  rw [verifierReadTrace, tableQueryLog_bind]
  exact List.mem_append_left _ h

private theorem traceNext {A B : Type} (P : OracleComp VerifierReads A)
    (next : A → OracleComp VerifierReads B) {log : VerifierReads.QueryLog}
    (all : ∀ a, log ⊆ verifierReadTrace H sh (next a)) :
    log ⊆ verifierReadTrace H sh (P >>= next) := by
  intro q h
  rw [verifierReadTrace, tableQueryLog_bind]
  exact List.mem_append_right _ (all _ h)

private theorem xmdTrace (payload dst : ByteArray) :
    fixedSourceXmdReadTrace H payload dst = verifierReadTrace H sh (sourceXmdReadTrace payload dst) := by
  unfold fixedSourceXmdReadTrace sourceXmdReadTrace verifierReadTrace
  split
  · rw [tableQueryLog_pure]
  · simp only [tableQueryLog_query_bind,tableQueryLog_pure]
    rfl

private theorem traceJobs (cache : VerifierReadAlists) {jobs : List SourceXmdJob}
    {payload dst : ByteArray} (member : (payload,dst) ∈ jobs) :
    fixedSourceXmdReadTrace H payload dst ⊆ verifierReadTrace H sh (sourceXmdJobs cache jobs) := by
  induction jobs generalizing cache with
  | nil => cases member
  | cons job jobs ih =>
    rw [sourceXmdJobs]
    rcases List.mem_cons.mp member with rfl | later
    · rw [xmdTrace (sh := sh)]
      exact traceFirst _ _
    · apply traceNext
      intro _
      exact ih _ later

private theorem traceSetup {Result : Type} (program : StagedFullSourceProgram Result)
    (target : Result → ByteArray) {payload dst message : ByteArray}
    (member : (payload,dst) ∈ program.credentials.setup)
    (hit : evalVerifierReads H sh (program.readTarget target) = some message) :
    fixedSourceXmdReadTrace H payload dst ⊆ verifierReadTrace H sh (program.readTarget target) := by
  have registered : program.registered = true := by
    rw [program.readTarget_eval] at hit
    split at hit
    · assumption
    · cases hit
  rw [StagedFullSourceProgram.readTarget, map_eq_bind_pure_comp]
  refine List.Subset.trans ?_ (traceFirst _ _)
  rw [StagedFullSourceProgram.read, ite_eq_left registered, map_eq_bind_pure_comp]
  refine List.Subset.trans ?_ (traceFirst _ _)
  rw [StagedFullSourceProgram.acquire]
  refine List.Subset.trans ?_ (traceFirst _ _)
  rw [sourceCredentialReads]
  apply traceNext
  intro _
  exact List.Subset.trans (traceJobs _ member) (traceFirst _ _)

/-- The existing one-credential staged ACL2 reader always acquired
the registered issuer's three actual XMD queries on a returned target,
even in the presence of earlier and later disclosure jobs. -/
theorem anonymousStaged_issuerTrace {request : AnnexPresentationRequest}
    (registration : AnnexRequestRegistration base request)
    (attrs : List RegisteredSourceDeviceAttribute) (wire : ByteArray)
    (emit : VerifierReadAlists → Acl2ExportValue) {message : ByteArray}
    (hit : evalVerifierReads H sh
      ((registeredStagedAcl2Export registration attrs wire emit).readTarget DecodedOriginalExport.target) =
        some message) :
    fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆ verifierReadTrace H sh
      ((registeredStagedAcl2Export registration attrs wire emit).readTarget DecodedOriginalExport.target) := by
  apply traceSetup _ _ _ hit
  change (bytes (configuredDomainPayload registration.native), bytes bbsDomainDst) ∈
    (registeredSourceCredentialPlan registration.native
      (fullEnvelopePresentation [registeredSourceCredentialConfig base] base.scope.pluginIds wire)).setup
  unfold registeredSourceCredentialPlan
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

end Staged

section Transcript

/-- Finite first-match byte transcript for precisely the issuer's three
domain queries. The caller can fix these cells before any wallet runs. -/
def issuerSetupRows (base : BbsEphRequest limbs N L) (table : ByteArray → BindingDigest) : VerifierReadAlists :=
  verifierReadAlists (fixedSourceXmdReadTrace table (bytes (configuredDomainPayload base)) issuerDomainTag)

private theorem shaBytes (n : Nat) : (be 32 n).data.toList = frameUint 32 n := by
  have h := blockKey_octets n 1 issuerDomainTag
  change octets ((be 32 n).push 1 ++ issuerDomainTag.push (UInt8.ofNat issuerDomainTag.size)) = _ at h
  simp only [octets, ByteArray.data_append, ByteArray.push, Array.toList_append, Array.toList_push,
    List.append_assoc] at h
  exact List.append_cancel_right h

/-- The standalone public issuer-domain program and the three-cell
transcript give exactly the same field element. -/
theorem issuerSetupScalar_read (base : BbsEphRequest limbs N L) (table : ByteArray → BindingDigest) :
    issuerSetupScalar base (issuerSetupRows base table) =
      some ((AuxiliaryTransfer.run (issuerDomainRead (bytes (configuredDomainPayload base))) table : Nat) :
        BLSScalar) := by
  let payload := bytes (configuredDomainPayload base)
  let k0 := b0Key payload issuerDomainTag
  let k1 := blockKey (table k0).val 1 issuerDomainTag
  let k2 := blockKey ((table k0).val ^^^ (table k1).val) 2 issuerDomainTag
  let row := fun k => (octets k, frameUint 32 (table k).val)
  let rows : VerifierReadAlists := ⟨[row k0,row k1,row k2],[]⟩
  have width : issuerDomainTag.size ≤ 255 := by decide
  have exactRows : issuerSetupRows base table = rows := by
    simp only [issuerSetupRows, fixedSourceXmdReadTrace, ite_eq_right (Nat.not_lt.mpr width)]
    change (⟨[(octets k0, (be 32 (table k0).val).data.toList), (octets k1, (be 32 (table k1).val).data.toList),
      (octets k2, (be 32 (table k2).val).data.toList)], []⟩ : VerifierReadAlists) = rows
    simp only [shaBytes]
    rfl
  have injective : Function.Injective octets := Function.LeftInverse.injective bytes_octets
  have ne10 : octets k1 ≠ octets k0 := injective.ne (b0Key_ne_blockKey _ _ _ _).symm
  have ne20 : octets k2 ≠ octets k0 := injective.ne (b0Key_ne_blockKey _ _ _ _).symm
  have ne21 : octets k2 ≠ octets k1 := injective.ne (blockKeys_round_ne _ _ _ _).symm
  have cells (k) (found : k = k0 ∨ k = k1 ∨ k = k2) :
      rows.sha.lookup (octets k) = some (frameUint 32 (table k).val) := by
    rcases found with rfl | rfl | rfl <;> simp [rows,row,List.lookup,
      beq_eq_false_iff_ne.mpr ne10,beq_eq_false_iff_ne.mpr ne20,beq_eq_false_iff_ne.mpr ne21]
  have xmd := sourceXmdWordAt_eq_fixedExpand rows table payload issuerDomainTag width
    (cells k0 (.inl rfl)) (cells k1 (.inr (.inl rfl))) (cells k2 (.inr (.inr rfl)))
  rw [issuerSetupScalar,exactRows,xmd,issuerDomainRead_fixed]
  exact congrArg some (ZMod.natCast_mod (toFieldWord (fixedExpand table payload issuerDomainTag)).val blsOrder).symm

end Transcript

section Application
open CommonEvidence
variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {p : Profile}
variable {binding : family.OriginalSourceBinding (profile := p) configs
  (primitives base family.pairing family.bp2 base.issuer)}
variable {bls : Value → Option BlsG1} {raw : DecoratedWire}
variable {H : ByteArray → BindingDigest} {sh : ByteArray → Prefix128}
variable {pk : family.issuerModel.PK} {n : Nonce} {input : Input} {message : ByteArray}

/-- Fix the issuer's setup table independently of the table H of the
presentation. With the registered staged reader, the extra check follows
from the ordinary export check and retention of just those three setup
cells. No agreement on any other query is needed between setup and H. -/
theorem anonymousStaged_checkOfIssuerSetup
    (issuerTable : ByteArray → BindingDigest)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) =
      some ((AuxiliaryTransfer.run (issuerDomainRead (bytes (configuredDomainPayload base))) issuerTable : Nat) :
        BLSScalar))
    (registration : AnnexRequestRegistration base (template.atNonce (family.nonce n)))
    (attrs : List RegisteredSourceDeviceAttribute) (emit : VerifierReadAlists → Acl2ExportValue)
    (shared : input.covers (issuerSetupRows base issuerTable) = true) :
    let P := (registeredStagedAcl2Export registration attrs raw.1 emit).readTarget DecodedOriginalExport.target
    evalVerifierReads H sh P = some message →
    check bls binding pk n raw H sh P input = some message →
    checkWithDomain bls binding pk n raw H sh P input
      (AuxiliaryTransfer.run (issuerDomainRead (bytes (configuredDomainPayload base))) issuerTable) = some message := by
  intro P hit checked
  let domain := AuxiliaryTransfer.run (issuerDomainRead (bytes (configuredDomainPayload base))) issuerTable
  have canonical : (domain : BLSScalar).val = domain := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    exact Nat.mod_lt _ (by decide)
  have guarded := anonymousCheck_of_setupCells (domain : BLSScalar) installed (issuerSetupRows base issuerTable)
    ((issuerSetupScalar_read base issuerTable).trans installed.symm) checked
    (anonymousStaged_issuerTrace registration attrs raw.1 emit hit) shared
  rw [canonical] at guarded
  exact guarded

end Application

section Independence

/-- Last SHA query of the registered XMD expansion, after observing
the two replies that determine its address. -/
def issuerLastAddress (H : ByteArray → BindingDigest) (payload : ByteArray) : ByteArray :=
  let b0 := H (b0Key payload issuerDomainTag)
  let b1 := H (blockKey b0.val 1 issuerDomainTag)
  blockKey (b0.val ^^^ b1.val) 2 issuerDomainTag

private theorem changedBlock (H : ByteArray → BindingDigest) (payload : ByteArray) (value : BindingDigest) :
    let b0 := H (b0Key payload issuerDomainTag)
    let b1 := H (blockKey b0.val 1 issuerDomainTag)
    fixedExpand (Function.update H (issuerLastAddress H payload) value) payload issuerDomainTag =
      output b1 value := by
  simp only [fixedExpand, issuerLastAddress, Function.update_of_ne (b0Key_ne_blockKey _ _ _ _),
    Function.update_of_ne (blockKeys_round_ne _ _ _ _), Function.update_self]

/-- At any fixed payload one can change just the last SHA cell to give
a word different from any prescribed static domain. Both earlier replies,
including the seed used to select that last cell, stay unchanged. -/
theorem issuerDomain_independent (H : ByteArray → BindingDigest) (payload : ByteArray) (domain : Nat) :
    ∃ H' : ByteArray → BindingDigest, (∀ key, key ≠ issuerLastAddress H payload → H' key = H key) ∧
      domain ≠ bbsScalarView (toFieldWord (fixedExpand H' payload issuerDomainTag)) := by
  by_contra! same
  have prescribed (v : BindingDigest) :=
    same (Function.update H (issuerLastAddress H payload) v) (fun _ ne => Function.update_of_ne ne _ _)
  have impossible := (prescribed ⟨0,by decide⟩).symm.trans (prescribed ⟨2^128,by decide⟩)
  simp only [changedBlock, bbsScalarView, toFieldWord_output_val, Nat.zero_div, Nat.add_zero,
    Nat.div_self (by decide : 0 < (2:Nat)^128), bbsScalarOrder] at impossible
  omega

/-- Even a complete three-query trace need not reproduce the installed
scalar. This is independence of the setup and table data, without any
claim that a mismatched presentation would pass a particular verifier. -/
theorem issuerSetupRows_can_differ (H : ByteArray → BindingDigest) (domain : BLSScalar)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some domain) :
    ∃ H' : ByteArray → BindingDigest,
      (∀ key, key ≠ issuerLastAddress H (bytes (configuredDomainPayload base)) → H' key = H key) ∧
      issuerSetupScalar base (issuerSetupRows base H') ≠
        base.hashToScalar bbsDomainDst (configuredDomainPayload base) := by
  obtain ⟨H',kept,different⟩ :=
    issuerDomain_independent H (bytes (configuredDomainPayload base)) domain.val
  refine ⟨H',kept,?_⟩
  rw [installed,issuerSetupScalar_read,issuerDomainRead_fixed]
  intro same
  apply different
  rw [← Option.some.inj same, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact Nat.mod_lt _ (by decide)

variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Row" => LayoutRow base × WalletLog honest

/-- If the supplied full source never queried this final address, the
reader equations admit the same wire and accepted view at a table where
the domain comparison fails. This concerns the universal table/row premise
of the registered bound, without asserting any particular sampling law. -/
theorem anonymousOriginal_unreadIssuerCell (domain : Nat)
    {p : Profile} {pk : I.PK} {nonce : ByteArray} {H : ByteArray → BindingDigest} {sh : ByteArray → Prefix128}
    {o : Row} (facts : OriginalRowReads base I v parsed req source p pk nonce H sh o)
    {acc : RetainedAcceptance BlsG1 L limbs} (accepted : o.1.original.accepted = some acc)
    (miss : ∀ q ∈ verifierReadTrace H sh (source p pk nonce o.1.original.wire),
      q.1 ≠ .inl (issuerLastAddress H (bytes (configuredDomainPayload base)))) :
    ∃ (H' : ByteArray → BindingDigest) (o' : Row), OriginalRowReads base I v parsed req source p pk nonce H' sh o' ∧
      o'.1.original.wire = o.1.original.wire ∧
      o'.1.original.accepted = some ⟨acc.view, H' acc.view.target.message⟩ ∧
      domain ≠ bbsScalarView (toFieldWord (fixedExpand H' (bytes (configuredDomainPayload base)) issuerDomainTag)) := by
  let wire := o.1.original.wire
  obtain ⟨H',unchanged,different⟩ := issuerDomain_independent H (bytes (configuredDomainPayload base)) domain
  have same : evalVerifierReads H' sh (source p pk nonce wire) = evalVerifierReads H sh (source p pk nonce wire) := by
    apply evalVerifierReads_eq_of_trace
    intro q found
    have away := miss q found
    rw [verifierReadTrace_responses H sh _ q found]
    rcases q with ⟨key | key,word⟩
    · exact unchanged key (fun h => away (congrArg Sum.inl h))
    · rfl
  let reader := encodedRegisteredReader base I (fun x : ByteArray => x) req source
  have kept : evalVerifierReads H' sh (reader p pk nonce wire) =
      evalVerifierReads H sh (reader p pk nonce wire) := by
    unfold reader encodedRegisteredReader registeredMode1Reader evalVerifierReads
    rw [simulateQ_map,simulateQ_map]
    exact congrArg _ same
  have old : evalVerifierReads H sh (reader p pk nonce wire) = some acc.view := by
    rw [facts.original] at accepted
    obtain ⟨view,hit,result⟩ := Option.map_eq_some_iff.mp accepted
    exact hit.trans (congrArg some (congrArg RetainedAcceptance.view result))
  let original := retainedReadAt reader H' sh p pk nonce wire
  let observed := evalVerifierReads H' sh (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
  let center := observed.map fun b => (⟨b.binding,H' (bbsB0Address base.pedersen v b)⟩ : Center)
  refine ⟨H', (⟨⟨wire,original⟩,observed,center⟩,o.2), ⟨rfl,rfl,rfl⟩, rfl, ?_, different⟩
  change original = _
  unfold original retainedReadAt
  rw [kept,old]
  rfl

end Independence

end DeviceBinding.AnonymousEnrollment.Search.Runtime

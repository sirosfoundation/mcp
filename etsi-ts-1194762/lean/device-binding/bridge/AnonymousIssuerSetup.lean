-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerDomain

/-! A finite receipt for the sampled issuer and a first-match consistency
test on the original reader's SHA log. Neither operation changes the
reader, the acceptance predicate, or the distribution of SHA tables. -/
namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence

set_option maxRecDepth 10000
set_option maxHeartbeats 600000
variable {L limbs N honest controlled : Nat} {base : BbsEphRequest limbs N L}
variable {template : AnnexPresentationRequest} {State Nonce K GT : Type}
variable [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

namespace IssuerReceipt

/-- Interpret the issuer's hash-to-scalar callback by first-match XMD
lookup in its finite pre-issuance table. -/
def hash (cells : VerifierReadAlists) : BbsHashToScalar :=
  fun dst payload => (sourceXmdWordAt cells (bytes payload) (bytes dst)).map Nat.cast

/-- Check the key actually used by issuance. Run the existing key
provisioning call on the same scalar, pairing base, header and generators
against the setup transcript and compare the resulting public fields. -/
def confirms {setup : BbsIssuerSetup L} (cells : VerifierReadAlists)
    (key : ConfiguredBbsSigningKey setup) : Bool :=
  let registered := {setup with hashToScalar := hash cells}
  (registered.provisionKey key.scalar).any fun supplied =>
    decide (supplied.publicKey.wire = key.publicKey.wire ∧ supplied.domain = key.domain)

/-- If this transcript supplied the real setup callback, the existing
domain read and the nonidentity check suffice for confirmation. -/
theorem confirms_of_hash {setup : BbsIssuerSetup L} (cells : VerifierReadAlists)
    (key : ConfiguredBbsSigningKey setup) (configured : setup.hashToScalar = hash cells) :
    confirms cells key = true := by
  unfold confirms
  rw [← configured]
  change (setup.provisionKey key.scalar).any _ = true
  rw [BbsIssuerSetup.provisionKey_of_domain setup _ key.nonidentity key.domainRead]
  simp [ConfiguredBbsSigningKey.publicKey]

/-- Successful re-provisioning gives the installed scalar at the
actual configured issuer bytes, provided the sampled key was selected. -/
theorem confirms_scalar {bp2 : BlsG2} {cells : VerifierReadAlists}
    {key : ConfiguredBbsSigningKey (base.issuerSetup bp2)}
    (confirmed : confirms cells key = true)
    (wire : key.publicKey.wire = base.scope.issuerKey) :
    issuerSetupScalar base cells = some key.domain := by
  let setup := {base.issuerSetup bp2 with hashToScalar := hash cells}
  unfold confirms at confirmed
  change (setup.provisionKey key.scalar).any _ = true at confirmed
  cases h : setup.provisionKey key.scalar with
  | none => rw [h] at confirmed; contradiction
  | some supplied =>
    rw [h] at confirmed
    have same : supplied.publicKey.wire = key.publicKey.wire ∧ supplied.domain = key.domain :=
      of_decide_eq_true confirmed
    have read := supplied.publicKey.domainRead
    change hash cells bbsDomainDst
      (bbsDomainPayload supplied.publicKey.wire (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
        some supplied.domain at read
    rw [same.1,wire,same.2] at read
    exact read


/-- Check only SHA log consistency. Repeated addresses, within or
across phases, must always carry the same byte reply. The actual
verifier calls, including any repeated calls, provide the second log. -/
def sharesSha (cells : VerifierReadAlists) (trace : VerifierReads.QueryLog) : Bool :=
  let rows := cells.sha ++ (verifierReadAlists trace).sha
  repliesMatch rows rows

private theorem lookupConsistent {rows : VerifierReplyAlist} (f : Octets → Octets)
    (ok : ∀ row ∈ rows, row.2 = f row.1) (key value : Octets) (member : (key,value) ∈ rows) :
    rows.lookup key = some value := by
  induction rows with
  | nil => cases member
  | cons row rest ih =>
    rcases row with ⟨k,v⟩
    by_cases same : key = k
    · subst k
      have eq : v = value := (ok _ List.mem_cons_self).trans (ok _ member).symm
      simp [eq]
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      rcases List.mem_cons.mp member with h | h
      · exact (same (congrArg Prod.fst h)).elim
      · exact ih (fun row mem => ok row (List.mem_cons_of_mem _ mem)) h

/-- A setup transcript and an original read supplied by one total SHA
table pass the finite test, regardless of what other queries occur. -/
theorem sharesSha_of_table {cells : VerifierReadAlists} (H : ByteArray → BindingDigest)
    (sh : ByteArray → Prefix128) {A : Type} (P : OracleComp VerifierReads A)
    (stored : ∀ row ∈ cells.sha, row.2 = (be 32 (H (bytes row.1)).val).data.toList) :
    sharesSha cells (verifierReadTrace H sh P) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨key,value⟩ member
  apply decide_eq_true
  refine lookupConsistent (fun k => (be 32 (H (bytes k)).val).data.toList) ?_ key value member
  intro row h
  rcases List.mem_append.mp h with left | right
  · exact stored row left
  · exact (verifierReadAlists_agree H sh P).1 row right

/-- In particular, the three actual issuer XMD queries and a later
verifier reusing the same table always pass this test. -/
theorem sharesSha_issuerSetupRows (base : BbsEphRequest limbs N L)
    (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) {A : Type} (P : OracleComp VerifierReads A) :
    sharesSha (issuerSetupRows base H) (verifierReadTrace H sh P) = true := by
  apply sharesSha_of_table
  let payload := bytes (configuredDomainPayload base)
  have trace : fixedSourceXmdReadTrace H payload issuerDomainTag =
      verifierReadTrace H sh (sourceXmdReadTrace payload issuerDomainTag) := by
    have width : issuerDomainTag.size ≤ 255 := by decide
    simp only [fixedSourceXmdReadTrace,sourceXmdReadTrace,ite_eq_right (Nat.not_lt.mpr width),
      verifierReadTrace,tableQueryLog_query_bind,tableQueryLog_pure]
    rfl
  change ∀ row ∈ (verifierReadAlists (fixedSourceXmdReadTrace H payload issuerDomainTag)).sha, _
  rw [trace]
  exact (verifierReadAlists_agree H sh _).1

private theorem repliesSubset {joint rows smaller : VerifierReplyAlist}
    (pass : repliesMatch joint rows = true) (incl : smaller ⊆ rows) : repliesMatch joint smaller = true :=
  List.all_eq_true.mpr fun row mem => List.all_eq_true.mp pass row (incl mem)

/-- A successful receipt and a successful staged read with consistent
logs agree because the same three first-match cells drive both XMD
expansions. No equality of the resulting domain words is assumed. -/
theorem scalar_at_read {cells : VerifierReadAlists} {d : BLSScalar}
    {H : ByteArray → BindingDigest} {trace : VerifierReads.QueryLog}
    (issued : issuerSetupScalar base cells = some d)
    (shared : sharesSha cells trace = true)
    (acquired : fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆ trace) :
    issuerSetupScalar base (issuerSetupRows base H) = some d := by
  let joint := cells.append (verifierReadAlists trace)
  have both : repliesMatch joint.sha joint.sha = true := shared
  have setupRows : repliesMatch joint.sha cells.sha = true :=
    repliesSubset both (fun _ h => List.mem_append_left _ h)
  have readRows : repliesMatch joint.sha (issuerSetupRows base H).sha = true := by
    apply repliesSubset both
    intro q found
    obtain ⟨request,seen,same⟩ := List.mem_filterMap.mp found
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨request,acquired seen,same⟩)
  obtain ⟨s,left,scalar⟩ := Option.map_eq_some_iff.mp issued
  obtain ⟨r,right,_⟩ := Option.map_eq_some_iff.mp (issuerSetupScalar_read base H)
  have setupRead := sourceXmdWordAt_repliesMatch (retained := joint) (setup := cells) setupRows left
  have now := sourceXmdWordAt_repliesMatch (retained := joint) (setup := issuerSetupRows base H) readRows right
  have same := Option.some.inj (now.symm.trans setupRead)
  subst r
  exact Option.map_eq_some_iff.mpr ⟨s,right,scalar⟩

variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {p : Profile}
variable {binding : family.OriginalSourceBinding (profile := p) configs
  (primitives base family.pairing family.bp2 base.issuer)}
variable {bls : Value → Option BlsG1} {raw : DecoratedWire}
variable {H : ByteArray → BindingDigest} {sh : ByteArray → Prefix128}
variable {P : OracleComp VerifierReads (Option ByteArray)} {input : Input} {message : ByteArray}
variable {pk : family.issuerModel.PK} {n : Nonce}

omit [DecidableEq GT] in
/-- The registered issuer and the seed reader in the existing family
already determine the installed canonical domain. -/
theorem installed (family : ConfiguredRawFamily base template Nonce K GT)
    (issuer : ConfiguredBbsPublicKey (base.issuerSetup family.bp2)) (point : issuer.point = base.issuer) :
    base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (issuer.domain.val : BLSScalar) := by
  have same : (family.seed.2.configuredPublicKey family.bp2) = issuer :=
    ConfiguredBbsPublicKey.eq_iff_point.mpr point.symm
  rw [ZMod.natCast_zmod_val, ← same]
  exact family.seed.2.configuredDomainReply

/-- Only the sampled key's pre-existing setup transcript and the SHA
calls made by P are compared. The original exporter still has to pass
the ordinary checker on the actual wire, table and target. -/
theorem guarded (k : K) (cells : VerifierReadAlists)
    (selected : pk = family.issuerModel.pk k)
    (confirmed : confirms cells (family.key k) = true)
    (ordinary : check bls binding pk n raw H sh P input = some message)
    (shared : sharesSha cells (verifierReadTrace H sh P) = true)
    (acquired : fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆
      verifierReadTrace H sh P) :
    checkWithDomain bls binding pk n raw H sh P input pk.domain.val = some message := by
  obtain ⟨source⟩ := (check_source ordinary).2.2
  have wire : (family.key k).publicKey.wire = base.scope.issuerKey := by
    change (family.issuerModel.pk k).wire = _
    rw [← selected,source.issuerWire]
  have computed := scalar_at_read (confirms_scalar confirmed wire) shared acquired
  have covered : input.covers (verifierReadAlists (verifierReadTrace H sh P)) = true := by
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp ordinary
    split at out
    · rename_i pass
      exact (Bool.and_eq_true_iff.mp pass).1
    · contradiction
  apply checkWithDomain_of_retained ordinary acquired
  have recorded := Input.covers_issuerDomain covered acquired
  rw [recorded, selected]
  rw [issuerSetupScalar_read,issuerDomainRead_fixed] at computed
  have eq := congrArg ZMod.val (Option.some.inj computed)
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide))] at eq
  exact congrArg some eq

end IssuerReceipt

end DeviceBinding.AnonymousEnrollment.Search.Runtime

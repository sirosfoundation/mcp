-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerCachedReductions
import AnonymousIssuerPrefixCache
import DeviceBinding.AnonymousRegisteredUnexplainedFinal

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration

namespace IssuerBridge
variable {honest controlled : Nat} {Nonce State : Type} [SampleableType Nonce]
variable (b : Session L limbs N honest controlled Nonce State) (p : Profile) (S T U V : Nat)
variable (keys : Fin honest → EnrollmentSecret) (initial : SharedShaXmd.Cache)
local notation "E" => RegisteredEvidence b.schema b.spec b.I.PK Nonce honest controlled
local notation "Ctx" => PublicPrefix b.schema b.I.PK BlsG1 State honest controlled
local notation "GP" => unifSpec + SignSpec BLSScalar BlsG1 L
local notation "Pub" => (honestPublicKey ∘ keys)
local notation "Log" => List (Fin L → BLSScalar)
local notation "Shot" => (Option Ctx × ((SharedShaXmd.Cache × LocalShakeCache) × List PrefixHashRead))
local notation "Trace" => b.I.K × Option E × Log


def unexpl (q : Option (b.I.K × E)) :=
  completedButUnexplained b.spec b.I b.v b.schema b.encode p b.valid S T U V b.check
    (q.map Prod.snd, fun _ => [])

noncomputable def relations (q : Option E) :=
  registeredRelationEvidenceOutput b.spec b.I b.v b.schema b.encode p S T U V b.valid
    tomGT tomHT b.check q

def otherBreaks (q : Option E) : Prop :=
  let r := relations b p S T U V q
  let g := allGens b.v.core.sg b.spec.pedersen
  IsGenRel g r.1 ∨ IsGenRel [tomGT,tomHT] r.2.1 ∨ IsGenRel g r.2.2

def ticket (q : Option (b.I.K × E)) : Prop :=
  issuerBreak b p S T U V q ∨ otherBreaks b p S T U V (q.map Prod.snd)

variable {root : BbsEphRequest limbs N L}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (d : Deployment root Nonce GT) (t : Parameters) (ports : d.PortsFor)
variable (choose : Parameters → (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : Parameters → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : Parameters → State → Nonce → OracleComp (WalletClient honest) ByteArray)
set_option quotPrecheck false
local notation "c" => (d.session t ports p choose pre wallet)
local notation "Row" => LayoutRow (c).spec × WalletLog honest
local notation "Ctx₀" => PublicPrefix (c).schema (c).I.PK BlsG1 State honest controlled
local notation "Ev" => RegisteredEvidence (c).schema (c).spec (c).I.PK Nonce honest controlled

/-- Only the original row's byte-reader obligation. The cells retained
by provisioning must be respected. No extraction success is assumed. -/
def Readback (prior : List PrefixHashRead) : Prop :=
  ∀ (n : Nonce) (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (o : Row),
    IssuerReceipt.Preserved prior H →
    OriginalRowReads (c).spec (c).I (c).v (c).parsed (c).req (c).source p (d.publicAt t) (d.encode n).val H sh o →
    o.1.original.accepted.isSome →
    ∃ center a, rowCenter (c).spec o = some center ∧ o.1.parsed = some a ∧ (c).check a = true

private theorem score (k : (c).I.K) (e : Ev) (H : ByteArray → BindingDigest)
    (bad : RegisteredAnnotatedObservedBreak (c).spec d.pairing d.bp2 d.draw (d.key t) (d.sign t)
      (d.publicAt t) rfl d.nd (ports.other t) (ports.plugins t) (ports.ok t) (c).schema d.encode p
      d.valid S T U V (some (H,k,e))) :
    ticket c p S T U V (some (k,e)) ∨
    selectedAuditAt (c).spec (c).I (c).v (c).parsed (c).schema (c).encode p (c).valid S T U V (fun _ _ => (c).check)
      H (some e) = true := by
  have split := registeredAnnotatedObservedBreak_cases_evidence (c).spec d.pairing d.bp2
    d.draw (d.key t) (d.sign t) (d.publicAt t) rfl d.nd (ports.other t) (ports.plugins t) (ports.ok t)
    (c).schema d.encode p d.valid S T U V (some (H,k,e),false,false,false) bad
  dsimp only at split
  rcases split with iss | gen | tom | ped | sel
  · exact .inl (.inl (registeredAnnotatedIssuerWins_events (c).spec (c).I (c).v (c).schema (c).encode
      p (c).valid S T U V (c).check (some (H,k,e)) iss))
  · exact .inl (.inr (.inl gen))
  · exact .inl (.inr (.inr (.inl tom)))
  · exact .inl (.inr (.inr (.inr ped)))
  · obtain ⟨H',k',e',eq,hit⟩ := sel
    have eq' : (H,k,e) = (H',k',e') := Option.some.inj eq
    cases eq'
    exact .inr (selectedAuditAt_reached_detects (c).spec (c).I (c).v (c).parsed (c).schema (c).encode
      p (c).valid S T U V (c).check H e hit)

/-- Pointwise cover of the completed-but-unexplained event on the SAME
family, including any hits at the four earlier provisioning addresses. -/
theorem row_cover (fit : limbs*root.transfer.reps ≤ 65536)
    (prior : List PrefixHashRead) (readback : Readback p d t ports choose pre wallet prior)
    (ctx : Ctx₀) (n : Nonce) (k : (c).I.K)
    (pk : ctx.issuerKey = (c).I.pk k) (dom : ctx.domain = (c).I.dom ((c).I.pk k))
    (domains : ∀ row ∈ ctx.issued, row.record.domain = (c).I.dom ((c).I.pk k))
    (reads : List PrefixHashRead) (ks : Finset ByteArray) (shake0 : LocalShakeCache)
    (logs : Logs honest) (H : ByteArray → BindingDigest) (rows : List Row)
    (seen : (H,rows) ∈ support (annotatedRows (c).spec (c).I (c).v (c).parsed (c).req (c).source p ctx.issuerKey
      (d.encode n).val reads ks keys ((c).wallet ctx.walletState n) shake0 logs S T U V))
    (kept : IssuerReceipt.Preserved prior H) :
    let returned := registeredEvidence (c).spec (c).I (c).schema p ctx n reads rows
    unexpl c p S T U V (returned.map (Prod.mk k)) →
      ticket c p S T U V (returned.map (Prod.mk k)) ∨
      fixedPriorScore p limbs (c).spec.transfer.reps reads H
        (rows.getLast?.bind (fun row => row.1.forkCenter)) = true ∨
      fieldB0Hit H (registeredFieldB0Pairs (c).spec p S T U V rows) = true ∨
      selectedAuditAt (c).spec (c).I (c).v (c).parsed (c).schema (c).encode p (c).valid S T U V
        (fun _ _ => (c).check) H returned = true := by
  intro returned bad
  obtain ⟨e,he,complete,miss⟩ := bad
  have eq : returned = some e := by simpa [Function.comp_def] using he
  rw [eq,Option.map_some]
  have same := registeredEvidence_some_rows (c).spec (c).I (c).schema p ctx n reads rows e eq
  have preEq := (registeredEvidence_prefix (c).spec (c).I (c).schema p ctx n reads rows e eq).2.2.2.2
  by_cases exc : rowsSearchExceptional (c).spec p (c).check (PrefixHashRead.shakeRootAt reads)
      (fun q => PrefixHashRead.shaAt q reads) H rows S T U V
  · have flag := registeredEvidence_exception_flags (c).spec (c).I (c).schema p S T U V (c).check
      ctx n reads rows e eq H (by simpa only [preEq,same] using exc)
    exact .inr (flag.imp_right .inl)
  obtain ⟨outside,x,words,shake,tab,F,tableEq,supported,rowsEq⟩ :=
    annotatedRows_supportedFamily (c).spec (c).I (c).v (c).parsed (c).req (c).source p keys ctx.issuerKey
      (d.encode n).val ((c).wallet ctx.walletState n) shake0 logs reads ks H rows seen
  have oldest : rows.getLast? = some (F (x,.inl ())) := by
    rw [rowsEq]
    exact registeredSchedule_oldest p (fun j => F (x,j)) (rowCenter (c).spec)
  obtain ⟨old,oldEq,oldAccept⟩ := registeredEvidence_oldestAccepted (c).spec (c).I (c).schema p ctx n reads rows e eq
  rw [same,oldest] at oldEq
  have accepted : (F (x,.inl ())).1.original.accepted.isSome := by
    rw [Option.some.inj oldEq,oldAccept]
    exact miss.1
  obtain ⟨sh,facts⟩ := Search.supportedFamily_oldestReads (c).spec (c).I (c).v (c).parsed (c).req (c).source
    (c).schema (c).wallet (c).encode p S T U V ctx n reads H outside x words shake tab F tableEq supported
  have honestIssuer : d.publicAt t = (c).I.pk k := (d.key_public t k).symm
  have prefixIssuer := pk.trans honestIssuer.symm
  rw [prefixIssuer] at facts
  obtain ⟨center,a,found,parsed,admit⟩ := readback n H sh _ kept facts accepted
  have byte := registeredEvidence_byteOriginal_domains (c).spec (c).I (c).schema p ctx n reads
    (fun m => (d.encode m).val) rows e k eq dom domains
  have result := nonexception_center_observedBreak (c).spec d.pairing d.bp2 d.draw
    (d.key t) (d.sign t) (d.publicAt t) rfl d.nd (ports.other t) (ports.plugins t) (ports.ok t)
    (c).schema (c).wallet (c).encode (c).req (c).source p (c).valid S T U V fit ctx n reads H outside x
    words shake tab F rows e k center a (some (H,k,e)) rfl dom d.indexes honestIssuer prefixIssuer
    supported tableEq rowsEq eq found parsed admit exc complete miss byte.1 byte.2 rfl
  exact (score p S T U V d t ports choose pre wallet k e H result).imp_right (fun h => .inr (.inr h))
end IssuerBridge
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime

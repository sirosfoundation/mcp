-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerCachedCover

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


set_option quotPrecheck false
local notation "Stage" => ((Option (Ctx × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "KStage" => ((Option ((b.I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "start" => registeredSearchSetupRawKeyed b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys
local notation "ordinary" => registeredSearchSetupRaw b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys (fun _ => [])
local notation "flags" => (Option (b.I.K × E) × Bool × Bool × Bool)
local notation "choice" => (fun (_ : b.I.PK) (_ : ByteArray) => b.check)

theorem starts (prior : List PrefixHashRead)
    (ok : PrefixCacheAgrees prior initial (fun _ => none))
    (st : KStage × SharedShaXmd.Cache) (seen : st ∈ support (runPublic start initial)) :
    PrefixCacheAgrees (st.1.1.1.2 ++ prior) st.2 st.1.1.2 ∧
    st.1.2 = (fun _ => []) ∧
    ∀ q word, PrefixHashRead.shaAt q prior = some word →
      PrefixHashRead.shaAt q (st.1.1.1.2 ++ prior) = some word := by
  have reached : (forgetKeyStage b.spec b.I b.schema st.1,st.2) ∈ support (runPublic ordinary initial) := by
    rw [← registeredSearchSetupRawKeyed_project b.spec b.I b.schema b.choose b.pre keys,rawRun_map,support_map]
    exact ⟨st,seen,rfl⟩
  have live := registered_live b.I b.schema b.choose b.pre (Nonce := Nonce) Pub keys
    (fun _ => []) prior initial ok reached
  refine ⟨live.1,live.2,?_⟩
  intro q word hit
  have cell := runPublic_extends start initial st seen (replayAddress 0 q) word ((ok.base q).trans hit)
  exact (live.1.base q).symm.trans cell

theorem reached_issuer
    (st : KStage × SharedShaXmd.Cache) (seen : st ∈ support (runPublic start initial))
    (k : b.I.K) (ctx : Ctx) (n : Nonce) (prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    ctx.issuerKey = b.I.pk k ∧ ctx.domain = b.I.dom (b.I.pk k) ∧
      ∀ row ∈ ctx.issued, row.record.domain = b.I.dom (b.I.pk k) := by
  have raw : st.1 ∈ support start := reached_of_simulateQ_run _ _ _ (by simpa only [runPublic] using seen)
  have ports : st.1.1 ∈ support (registeredPrefixPortsKeyedRecorded b.spec b.I b.schema b.choose b.pre
      (Nonce := Nonce) Pub) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [registeredSearchSetupRawKeyed,MultiUser.run] using raw)
  have setup : st.1.1.1 ∈ support (registeredSetupKeyedRecorded b.spec b.I b.schema b.choose b.pre
      (Nonce := Nonce) Pub) :=
    reached_of_simulateQ _ _ (reached_of_simulateQ_run _ _ _ (reached_of_simulateQ _ _ ports))
  simp only [registeredSetupKeyedRecorded,mem_support_bind_iff] at setup
  obtain ⟨⟨prepared',reads⟩,prefixSeen,rest⟩ := setup
  have sourceSeen : some (k,ctx) ∈ support (publicPrefixKeyed b.I b.schema b.choose b.pre Pub) := by
    rw [← recordPrefix_forget (publicPrefixKeyed b.I b.schema b.choose b.pre Pub),support_map]
    cases prepared' with
    | none =>
      simp only [support_pure,Set.mem_singleton_iff] at rest
      rw [rest] at prepared
      cases prepared
    | some pair =>
      simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at rest
      obtain ⟨_,_,eq⟩ := rest
      rw [eq] at prepared
      have same := (Prod.mk.inj (Option.some.inj prepared)).1
      exact ⟨(some pair,reads),prefixSeen,congrArg some same⟩
  exact ⟨publicPrefixKeyed_issuer b.I b.schema b.choose b.pre Pub _ sourceSeen k ctx rfl,
    publicPrefixKeyed_domains b.spec b.I b.schema b.choose b.pre Pub _ sourceSeen k ctx rfl⟩

noncomputable def probes (prior : List PrefixHashRead) (st : KStage) : OracleComp Raw flags :=
  registeredEvidenceKeyedSelectedReportAfter b.spec b.I b.v b.parsed b.req b.source b.schema
    b.wallet b.encode keys p b.valid choice S T U V
    (((st.1.1.1,st.1.1.2 ++ prior),st.1.2),st.2)

noncomputable def reported (prior : List PrefixHashRead) : ProbComp flags :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (start >>= probes b p S T U V keys prior) initial

def catches (z : flags) : Prop :=
  ticket b p S T U V z.1 ∨ z.2.1 = true ∨ z.2.2.1 = true ∨ z.2.2.2 = true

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


local notation "Stage₀" => ((Option (((c).I.K × Ctx₀) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "start₀" => registeredSearchSetupRawKeyed (c).spec (c).I (c).schema (c).choose (c).pre (Nonce := Nonce) keys

/-- On a jointly reached prefix, either the actual returned evidence
yields an issuer/commitment event or one of the three diagnostic flags
fires. The diagnostics see the original prefix including provisioning. -/
theorem report_cover (fit : limbs*root.transfer.reps ≤ 65536)
    (prior : List PrefixHashRead) (ok : PrefixCacheAgrees prior initial (fun _ => none))
    (readback : Readback p d t ports choose pre wallet prior)
    (z : Option ((c).I.K × Ev) × Bool × Bool × Bool)
    (hz : z ∈ support (reported c p S T U V keys initial prior))
    (bad : unexpl c p S T U V z.1) : catches c p S T U V z := by
  have split : reported c p S T U V keys initial prior =
      runPublic start₀ initial >>= fun st => Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (probes c p S T U V keys prior st.1) st.2 := by
    change Prod.fst <$> runPublic (start₀ >>= probes c p S T U V keys prior) initial =
      runPublic start₀ initial >>= _
    rw [rawRun_bind,map_bind]
    rfl
  rw [split,mem_support_bind_iff] at hz
  obtain ⟨st,hst,tail⟩ := hz
  obtain ⟨agree,_,extend⟩ := starts c keys initial prior ok st hst
  cases hprep : st.1.1.1.1 with
  | none =>
    simp [probes,registeredEvidenceKeyedSelectedReportAfter,hprep,Signing.Table.run] at tail
    subst z
    obtain ⟨e,he,_⟩ := bad
    cases he
  | some pair =>
    obtain ⟨⟨k,ctx⟩,n⟩ := pair
    obtain ⟨pk,dom,domains⟩ := reached_issuer c keys initial st hst k ctx n hprep
    let reads := st.1.1.1.2 ++ prior
    obtain ⟨ks,law⟩ := annotatedRows_withBothReportsAndSelected (c).spec (c).I (c).v (c).parsed
      (c).req (c).source (c).schema (c).wallet (c).encode keys p (c).valid
      (fun _ _ => (c).check) ctx n S T U V reads st.1.1.2 st.1.2 st.2 fit agree.base agree.pool
    have mapped := law.map (fun x => ((registeredEvidence (c).spec (c).I (c).schema p ctx n reads x.1.1).map
      (Prod.mk k),x.1.2.1,x.1.2.2,x.2))
    have draw := (support_eq_of_evalDistEq mapped)
    have reached : z ∈ _ := (Set.ext_iff.mp draw z).mpr (by
      simpa only [probes,registeredEvidenceKeyedSelectedReportAfter,hprep,Signing.Table.run,
        simulateQ_map,StateT.run_map,Functor.map_map,Function.comp_def,reads] using tail)
    rw [Functor.map_map,support_map] at reached
    obtain ⟨⟨H,rows⟩,seen,rfl⟩ := reached
    have kept : IssuerReceipt.Preserved prior H := by
      obtain ⟨outside,x,_,_,_,_,eq,_,_⟩ :=
        annotatedRows_supportedFamily (c).spec (c).I (c).v (c).parsed (c).req (c).source p keys ctx.issuerKey
          (d.encode n).val ((c).wallet ctx.walletState n) st.1.1.2 st.1.2 reads ks H rows seen
      rw [eq]
      exact fun q w hit => IssuerReceipt.preserved_fill reads _ q w (extend q w hit)
    exact row_cover p S T U V keys d t ports choose pre wallet fit prior readback ctx n k pk dom
      domains reads ks st.1.1.2 st.1.2 H rows seen kept bad
end IssuerBridge
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerFirstCall
import DeviceBinding.AnonymousRegisteredReturnedScan
import DeviceBinding.RegisteredSchemaDigest

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 170000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration


variable {honest controlled : Nat} {Nonce State : Type}

/-- The request naming digest and BBS domain are read once before issuance.
Only the issuer schema bytes, public key and generators enter these inputs. -/
structure Parameters where
  digest : BindingDigest
  domain : BLSScalar

def Parameters.schemaBytes (t : Parameters) : Octets := octets (be 32 t.digest.val)

theorem Parameters.width (t : Parameters) : t.schemaBytes.length = 32 := by
  change (be 32 t.digest.val).data.toList.length = 32
  rw [Array.length_toList]
  exact be_size 32 t.digest.val

def atTable (base : BbsEphRequest limbs N L) (H : ByteArray → BindingDigest) : Parameters :=
  ⟨H (registeredSchemaAddress base.scope.issuerSchema),
    (bbsScalarView (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag))
      : BLSScalar)⟩

def fetch (m : ByteArray) : OracleComp (Ports honest) BindingDigest :=
  (Ports honest).query (.inr m)

private theorem fetch_simulate (route : ByteArray → ByteArray) (m : ByteArray) :
    simulateQ (translatePort route) (fetch (honest := honest) m) = fetch (route m) := by
  simp only [fetch,simulateQ_spec_query,translatePort]

def prefixReads (base : BbsEphRequest limbs N L) (route : ByteArray → ByteArray) :
    OracleComp (Ports honest) Parameters := do
  let k := bytes (configuredDomainPayload base)
  let t := issuerDomainTag
  let name ← fetch (route (registeredSchemaAddress base.scope.issuerSchema))
  let b0 ← fetch (route (b0Key k t))
  let b1 ← fetch (route (blockKey b0.val 1 t))
  let b2 ← fetch (route (blockKey (b0.val ^^^ b1.val) 2 t))
  pure ⟨name,(bbsScalarView (toFieldWord (output b1 b2)) : BLSScalar)⟩

theorem prefixReads_fixed (route : ByteArray → ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (logs : Logs honest) :
    DigestSigning.fixedRun sha keys (prefixReads base route) logs =
      pure (atTable base (sha ∘ route),logs) := by
  simp only [prefixReads,fetch,fixedBind,fixedPure]
  rfl

theorem prefixReads_budget (route : ByteArray → ByteArray) :
    IsQueryBoundP (prefixReads base route : OracleComp (Ports honest) _)
      (fun q => nativeSignCost q = true) 0 ∧
    IsQueryBoundP (prefixReads base route : OracleComp (Ports honest) _)
      (fun q => q.isRight = true) 4 := by
  simp [prefixReads,fetch,isQueryBoundP_query_bind_iff,nativeSignCost,baseCost]

/-- A family of ordinary registered clients indexed by the two public replies.
The setup transmits only these replies. A separate registration check
is needed to relate the supplied issuer and verifier to those replies.
The selected issuer samples its own key in the standard issuance phase. -/
structure Session (L limbs N honest controlled : Nat) (Nonce State : Type) where
  spec : BbsEphRequest limbs N L
  I : Issuer BLSScalar BlsG1 L
  v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput spec) limbs N L spec.transfer I spec.pedersen
  parsed : ParsedBindingTail spec.pedersen v
  req : Profile → I.PK → ByteArray → AnnexPresentationRequest
  source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets)
  schema : Schema L spec.transfer.bx limbs
  choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey)
  pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State
  wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray
  encode : Nonce → AnnexVerifierNonce
  valid : spec.transfer.Valid
  check : InnerDigestNative.Observation (SelectedOutput spec) limbs spec.transfer.reps → Bool

variable (b : Session L limbs N honest controlled Nonce State) (p : Profile) (S T U V : Nat)

abbrev Evidence := Option (RegisteredEvidence b.schema b.spec b.I.PK Nonce honest controlled) × Logs honest
abbrev OriginalView := Option (Original b.schema b.I.PK Nonce BlsG1 honest controlled)

def fresh (z : Evidence b) : Prop :=
  completedHonestFresh b.spec b.I b.v b.schema b.encode p b.valid S T U V b.check z

variable [SampleableType Nonce]

noncomputable def play (pub : Fin honest → PublicKey) :=
  registeredReplayClient b.spec b.I b.v b.parsed b.req b.source b.schema b.choose b.pre
    (fun n => (b.encode n).val) b.wallet p S T U V pub

noncomputable def scan : Client honest :=
  returnedScanClient b.spec b.I b.v b.parsed b.req b.source b.schema b.choose b.pre b.wallet
    b.encode p b.valid S T U V b.check

noncomputable def firstOnly (pub : Fin honest → PublicKey) :=
  clientProgram ((registeredSetup b.I b.schema b.choose b.pre pub) >>=
    registeredFirst b.I b.schema b.wallet p
      (encodedRegisteredReader b.spec b.I (fun n => (b.encode n).val) b.req b.source))


variable (root : BbsEphRequest limbs N L)
variable (select : Parameters → Session L limbs N honest controlled Nonce State)

/-- Keep the table-derived setup with the actual physical output and both
log views. In particular no setup is dropped on a duplicate-key abort. -/
abbrev History := Σ t, Evidence (select t)
abbrev View := Σ t, OriginalView (select t)

noncomputable def playJoint (pub : Fin honest → PublicKey) :
    OracleComp (Ports honest) (Σ t, Option (RegisteredEvidence (select t).schema
      (select t).spec (select t).I.PK Nonce honest controlled)) := do
  let t ← prefixReads root (replayAddress 0)
  Sigma.mk t <$> play (select t) p S T U V pub

noncomputable def scanJoint : Client honest := fun pub => do
  let t ← prefixReads root (replayAddress 0)
  scan (select t) p S T U V pub

/-- An independent single execution with no search, no row selection and
no replay. SHA inputs are ordinary native bytes, without physical labels. -/
noncomputable def single (pub : Fin honest → PublicKey) :
    OracleComp (Ports honest) (View select) := do
  let t ← prefixReads root id
  Sigma.mk t <$> firstOnly (select t) p pub

noncomputable def physical (keys : Fin honest → EnrollmentSecret) :
    OracleComp Raw (History select) :=
  (fun z => ⟨z.1.1,z.1.2,z.2⟩) <$>
    MultiUser.run keys (playJoint p S T U V root select (honestPublicKey ∘ keys)) (fun _ => [])

noncomputable def experiment : ProbComp (History select) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (physical p S T U V root select keys) (fun _ => none)

noncomputable def original : ProbComp (View select) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest) (Prod.fst <$>
    MultiUser.run keys (single p root select (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none)

def retain (z : History select) : View select :=
  ⟨z.1,z.2.1.map RegisteredEvidence.original⟩

private theorem fixed_map {A B : Type} (f : A → B) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A) (log : Logs honest) :
    DigestSigning.fixedRun sha keys (f <$> P) log =
    (fun z => (f z.1,z.2)) <$> DigestSigning.fixedRun sha keys P log := by
  simp only [DigestSigning.fixedRun,MultiUser.run,simulateQ_map,StateT.run_map]

theorem physical_fixed (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    let t := atTable root (sha ∘ replayAddress 0)
    simulateQ (Signing.Table.fixed sha) (physical p S T U V root select keys) =
      (fun z => (⟨t,z⟩ : History select)) <$>
        DigestSigning.fixedRun sha keys
          (play (select t) p S T U V (honestPublicKey ∘ keys)) (fun _ => []) := by
  intro t
  rw [physical,simulateQ_map]
  unfold playJoint
  change _ <$> DigestSigning.fixedRun sha keys _ _ = _
  rw [fixedBind,prefixReads_fixed,pure_bind,fixed_map,Functor.map_map]

theorem scanJoint_fixed (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    let t := atTable root (sha ∘ replayAddress 0)
    simulateQ (Signing.Table.fixed sha) (trial keys (scanJoint p S T U V root select)) =
      simulateQ (Signing.Table.fixed sha) (trial keys (scan (select t) p S T U V)) := by
  intro t
  have h := fixedBind sha keys (prefixReads root (replayAddress 0)) (fun c =>
    scan (select c) p S T U V (honestPublicKey ∘ keys)) (fun _ => [])
  rw [prefixReads_fixed,pure_bind] at h
  unfold DigestSigning.fixedRun at h
  unfold trial scanJoint
  dsimp only
  rw [simulateQ_bind,simulateQ_bind,h]

/-- At every physical SHA function, the projected output has the single-pass
law for the very same selected issuer, registration, and original SHA reads. -/
theorem marginal_fixed (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    retain select <$> simulateQ (Signing.Table.fixed sha) (physical p S T U V root select keys) =ᵈ
      Prod.fst <$> DigestSigning.fixedRun sha keys
        (simulateQ (translatePort (replayAddress 0)) (single p root select (honestPublicKey ∘ keys)))
        (fun _ => []) := by
  let t := atTable root (sha ∘ replayAddress 0)
  let c := select t
  let label := replayAddress 0
  have setup : simulateQ (translatePort label)
      (prefixReads root id : OracleComp (Ports honest) _) = prefixReads root label := by
    simp only [prefixReads,simulateQ_bind,fetch_simulate,simulateQ_pure,id_eq]
  rw [physical_fixed,Functor.map_map,single,simulateQ_bind,setup,fixedBind,
      prefixReads_fixed,pure_bind,simulateQ_map,fixed_map,Functor.map_map]
  have h := registeredReplayClient_jointFirst c.spec c.I c.v c.parsed c.req c.source c.schema
    c.choose c.pre c.wallet (fun n => (c.encode n).val) p S T U V keys sha
  have a := afterPrefix_fixedOriginal label sha keys
    (registeredSetup (Nonce := Nonce) c.I c.schema c.choose c.pre (honestPublicKey ∘ keys))
    (registeredFirst c.I c.schema c.wallet p
      (encodedRegisteredReader c.spec c.I (fun n => (c.encode n).val) c.req c.source))
    (fun _ _ => pure ()) (fun _ => [])
  have eq := (h.trans a).map (fun z => (⟨t,z⟩ : View select))
  simp only [Functor.map_map] at eq
  exact eq

/-- Unconditional equality of original laws including the actual issuance
log, nonce, wire, acceptance and original per-key history. -/
theorem marginal :
    retain select <$> experiment p S T U V root select =ᵈ original p root select := by
  unfold experiment original
  rw [map_bind]
  apply _root_.EvalDistEq.bind_right
  intro keys
  let f : ByteArray ↪ ByteArray := ReplayTable.baseTag.trans ReplayTable.addressMap
  have route := native_route_original f keys
    (single p root select (honestPublicKey ∘ keys)) (fun _ => []) (fun _ => [])
  refine EvalDistEq.trans ?_ route
  have m {A B : Type} (g : A → B) (q : OracleComp Raw A) :
      g <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) q (fun _ => none) =
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (g <$> q) (fun _ => none) := by
    simp only [Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]
  rw [m]
  apply rawRun_law
  intro sha
  rw [simulateQ_map,simulateQ_map]
  exact marginal_fixed p S T U V root select keys sha

end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime

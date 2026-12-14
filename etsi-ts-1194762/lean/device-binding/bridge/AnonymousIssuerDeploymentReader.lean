-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerPrefixOldest
import DeviceBinding.AnonymousRegisteredIssuerPhysicalPrefixGame

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace JointRegistration

namespace Deployment
variable {L limbs N honest controlled : Nat} {Nonce State GT : Type}
  [AddCommGroup GT] [Module BLSScalar GT] {root : BbsEphRequest limbs N L}
variable (d : Deployment root Nonce GT) (t : Parameters) (ports : PortsFor d)

abbrev Seed := (n : AnnexVerifierNonce) × BbsEphOutput ((d.registration t).atNonce n).native

/-- Only the output type changes when specializing the registered reader to
one request nonce. The public verifier and the plugin's statement are retained. -/
private def restrictScalar {A B : Type} (f : A → B) (v : ScalarVerifierPort B) :
    ScalarVerifierPort A :=
  ⟨v.Stmt,v.Proof,v.Commit,v.fs,v.statement ∘ f,v.proof ∘ f,v.payload,v.payload_inj⟩

private def restrictPlugin {A B : Type} (f : A → B) {v : ScalarVerifierPort B}
    {pg : PedGens BlsG1} (v' : ScalarPluginPort v pg) :
    ScalarPluginPort (restrictScalar f v) pg :=
  ⟨v'.meaning,v'.extract,v'.sound,v'.wire ∘ f⟩

private def atSelected (n : Nonce) (out : BbsEphOutput ((d.registration t).atNonce (d.encode n)).native) :
    SelectedOutput (d.spec t) := ⟨(d.encode n).val,out⟩

/-- The nonce-specialized fallback is only for the existing raw-family API.
The actual selector in the replay experiment never receives this seed. -/
def family (seed : d.Seed t) :
    ConfiguredRawFamily (d.spec t) (d.request t) Nonce (IssuerReceipt.Scalar root d.bp2) GT where
  registration := d.registration t
  nonce := d.encode
  seed := seed
  bp2 := d.bp2
  pairing := d.pairing
  nondegenerate := d.nd
  keyGen := d.draw
  key := d.key t
  sign := d.sign t
  otherScalar := fun n i => restrictScalar (d.atSelected t n) (ports.other t i)
  otherPlugins := fun n i => restrictPlugin (d.atSelected t n) (ports.plugins t i)
  outsideChecks := fun n => ports.ok t ∘ d.atSelected t n

theorem domain_val (H : ByteArray → BindingDigest) (same : t = atTable root H) :
    t.domain.val = bbsScalarView (toFieldWord
      (fixedExpand H (bytes (configuredDomainPayload (d.spec t))) issuerDomainTag)) := by
  subst t
  let w := toFieldWord (fixedExpand H (bytes (configuredDomainPayload root)) issuerDomainTag)
  change ((bbsScalarView w : BLSScalar)).val = bbsScalarView w
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < blsOrder))

theorem domain_installed : (d.spec t).hashToScalar bbsDomainDst
    (configuredDomainPayload (d.spec t)) = some (t.domain.val : BLSScalar) := by
  rw [ZMod.natCast_zmod_val,d.domain]

variable [DecidableEq GT] (p : Profile)
variable (choose : Parameters → (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : Parameters → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : Parameters → State → Nonce → OracleComp (WalletClient honest) ByteArray)
set_option quotPrecheck false
local notation "client" => (d.session t ports p choose pre wallet)
local notation "rowType" => LayoutRow (client).spec × WalletLog honest

/-- The remaining manual source correspondence only concerns an original
reader result on its own bytes. It does not assert admission, issuance,
any verdict of the extractor, or equality to a preset domain. -/
def Projects : Prop :=
  ∀ n H sh wire (out : BbsEphOutput ((d.registration t).atNonce (d.encode n)).native),
    t = atTable root H → out.presentation = wire →
    evalVerifierReads H sh (fullEnvelope (d.spec t) ports.configs ports.plan
      (fun mode (pk : ConfiguredBbsPublicKey ((d.spec t).issuerSetup d.bp2)) => ports.read t mode pk.wire)
      p (d.publicAt t) (d.encode n).val wire) = some out.envelope →
    ∃ binding : (d.family t ports ⟨d.encode n,out⟩).OriginalSourceBinding
      (profile := p) ports.configs (primitives (d.spec t) d.pairing d.bp2 root.issuer),
      ∀ msg, evalVerifierReads H sh (ports.read t p (d.publicAt t).wire (d.encode n).val wire) = some msg →
        Nonempty (OriginalAcceptedSource binding (d.publicAt t) n
          (wire,publishedRowsAt ports.plan H sh wire) H sh msg)

theorem readback (projects : d.Projects t ports p)
    (n : Nonce) (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (o : rowType)
    (same : t = atTable root H)
    (facts : OriginalRowReads (client).spec (client).I (client).v (client).parsed (client).req
      (client).source p (d.publicAt t) (d.encode n).val H sh o)
    (accepted : o.1.original.accepted.isSome) :
    ∃ c a, rowCenter (client).spec o = some c ∧ o.1.parsed = some a ∧ (client).check a = true := by
  have kept := accepted
  rw [facts.original] at kept
  simp only [retainedReadAt,Option.isSome_map] at kept
  have parsed := (parsedReadback_isSome (client).spec (client).I (client).v (client).parsed
    (client).req (client).source p (d.publicAt t) (d.encode n).val o.1.original.wire H sh).trans kept
  obtain ⟨observed,native⟩ := Option.isSome_iff_exists.mp parsed
  obtain ⟨_,_,out,fullRead,dispatch,_⟩ := selectedReadback (client).spec (client).I (client).v (client).parsed
    (client).req (client).source p (d.publicAt t) (d.encode n).val sh H o.1.original.wire observed native
  obtain ⟨binding,source⟩ := projects n H sh o.1.original.wire out same (dispatchBytes dispatch).2
    (fullRead.trans (congrArg some (dispatchBytes dispatch).1.symm))
  exact retainedOriginal_isSearchCenter (d.family t ports ⟨d.encode n,out⟩) (d.publicAt t) rfl
    (ports.other t) (ports.plugins t) (ports.ok t) p n (d.publicAt t) ports.configs ports.plan
    binding (client).req (fun mode pk => ports.read t mode pk.wire) d.valid t.domain.val
    (d.domain_installed t) H sh o (d.domain_val t H same) rfl
    source facts.original facts.parsedResult facts.center accepted

variable [SampleableType Nonce]
theorem admission (S T U V : Nat) (fitI : limbs*root.transfer.reps ≤ 65536)
    (projects : ∀ t, d.Projects t ports p)
    (keys : Fin honest → EnrollmentSecret)
    (a : (Parameters × List PrefixHashRead) × Cache) (ha : a ∈ support (setupLaw root)) :
    let b := d.session a.1.1 ports p choose pre wallet
    ∀ rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchSetupRaw b.spec b.I b.schema b.choose b.pre (Nonce := Nonce) keys (fun _ => []) >>=
          registeredSearchAfter b.spec b.I b.v b.parsed b.req b.source b.schema b.wallet b.encode keys p S T U V) a.2),
      ∀ o, rows.getLast? = some o → o.1.original.accepted.isSome →
        ∃ c v, rowCenter b.spec o = some c ∧ o.1.parsed = some v ∧ b.check v = true := by
  intro b rows hr o hlast accepted
  obtain ⟨k,_,n,H,sh,same,facts⟩ :=
    oldest_live b.spec b.I b.v b.parsed b.req b.source b.schema b.choose b.pre b.wallet b.encode
      keys p S T U V root a ha fitI rows o hr hlast
  have eq : b.I.pk k = d.publicAt a.1.1 := d.key_public a.1.1 k
  rw [eq] at facts
  exact d.readback a.1.1 ports p choose pre wallet (projects _) n H sh o same facts accepted

end Deployment

end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime

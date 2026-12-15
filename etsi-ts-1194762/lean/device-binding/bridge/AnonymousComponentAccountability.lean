-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerDeploymentAccountability
import AnonymousEvidenceDomain
import CommonEvidenceAssembly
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

open Signing.ReplayAuxiliary ENNReal
set_option exponentiation.threshold 1024
namespace Deployment
variable {L limbs N honest controlled : Nat} {Nonce State GT : Type}
  [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT] {root : BbsEphRequest limbs N L}
variable (d : Deployment root Nonce GT) (ports : PortsFor d) (p : Profile)

/-- Use the current registered table. No independent domain is picked,
and the presentation need not query the setup cells a second time. -/
theorem components_domain (t : Parameters) (sameH : ByteArray → BindingDigest)
    (same : t = atTable root sameH) (sh : ByteArray → Prefix128) (n : Nonce)
    (wire : ByteArray) (out : BbsEphOutput ((d.registration t).atNonce (d.encode n)).native)
    {bls : Value → Option BlsG1} {msg : ByteArray}
    {binding : (d.family t ports ⟨d.encode n,out⟩).OriginalSourceBinding
      (profile := p) ports.configs (primitives (d.spec t) d.pairing d.bp2 root.issuer)}
    (parts : Components bls binding n (wire,publishedRowsAt ports.plan sameH sh wire) sameH sh msg) :
    let P := ports.read t p (d.publicAt t).wire (d.encode n).val wire
    let table := verifierReadAlists (verifierReadTrace sameH sh P)
    let input := (parts.eph.exported table).input
    input.tables = some table ∧
    checkWithDomain bls binding (d.publicAt t) n (wire,publishedRowsAt ports.plan sameH sh wire)
      sameH sh P input t.domain.val = some msg := by
  intro P table input
  refine ⟨(parts.eph.exported table).tables, ?_⟩
  have key : (d.publicAt t).wire = (d.spec t).scope.issuerKey := d.issuerWire
  have ok := (parts.eph.checked_trace (family := d.family t ports ⟨d.encode n,out⟩) (pk := d.publicAt t) key P).trans (congrArg some parts.target)
  change check bls binding (d.publicAt t) n _ sameH sh P input = some msg at ok
  obtain ⟨target, ht, ret⟩ := Option.bind_eq_some_iff.mp ok
  split at ret
  · rename_i pass
    cases Option.some.inj ret
    obtain ⟨coverage, projected⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨c, hp⟩ := Option.isSome_iff_exists.mp projected
    have eq := c.domain_eq.trans (d.domain_val t sameH same).symm
    simp [checkWithDomain, ht, coverage, hp, eq]
  · contradiction

/-- External inputs are local BBS and EPH interpretation and a selection
on the reached bytes. They do not include a checked export, a domain
equality, replay, or the assembled source witness. -/
def LocalComponents (t : Parameters) (bls : Value → Option BlsG1) : Prop :=
  ∀ n H sh wire (out : BbsEphOutput ((d.registration t).atNonce (d.encode n)).native),
    t = atTable root H → out.presentation = wire →
    evalVerifierReads H sh (fullEnvelope (d.spec t) ports.configs ports.plan
      (fun mode (pk : ConfiguredBbsPublicKey ((d.spec t).issuerSetup d.bp2)) => ports.read t mode pk.wire)
      p (d.publicAt t) (d.encode n).val wire) = some out.envelope →
    ∃ binding : (d.family t ports ⟨d.encode n,out⟩).OriginalSourceBinding
      (profile := p) ports.configs (primitives (d.spec t) d.pairing d.bp2 root.issuer),
      ∀ msg, evalVerifierReads H sh (ports.read t p (d.publicAt t).wire (d.encode n).val wire) = some msg →
        Nonempty (Components bls binding n (wire,publishedRowsAt ports.plan H sh wire) H sh msg)

theorem projects_of_components (t : Parameters) {bls : Value → Option BlsG1}
    (given : d.LocalComponents ports p t bls) : d.Projects t ports p := by
  intro n H sh wire out same bytesEq read
  obtain ⟨binding, parts⟩ := given n H sh wire out same bytesEq read
  refine ⟨binding, ?_⟩
  intro msg actual
  obtain ⟨c⟩ := parts msg actual
  have checked := (d.components_domain ports p t H same sh n wire out c).2
  exact (checkWithDomain_source checked).2.2.2

variable (choose : Parameters → (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : Parameters → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : Parameters → State → Nonce → OracleComp (WalletClient honest) ByteArray)
set_option quotPrecheck false
local notation "sel" => (fun t => d.session t ports p choose pre wallet)
variable [SampleableType Nonce]

open IssuerBridge
variable (S T U V : Nat)

theorem accountability_of_components
    (fitI : limbs * root.transfer.reps ≤ 65536)
    {bls : Value → Option BlsG1} (parts : ∀ t, d.LocalComponents ports p t bls)
    (qKeys qIssue h s r ht hx hb hs : Nat)
    (keyBound : ∀ t pub, IsQueryBoundP (choose t pub) prefixHashQuery qKeys)
    (issueBound : ∀ t owners, IsQueryBoundP (pre t owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk n wire, IsQueryBoundP ((sel t).source p pk (d.encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (mass : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    (retain sel <$> experiment p S T U V root sel =ᵈ original p root sel) ∧
    Pr{let z ← experiment p S T U V root sel}[failed p S T U V sel z] ≤
      (searchCost root p S T U V qKeys qIssue h s r ht hx hb hs ν +
        (reductionPrice p S T U V root sel +
          ((priorPrice p qKeys qIssue h s r ν + fieldPrice root p S T U V qKeys qIssue h s r) +
            selectedPrice p S T U V limbs root.transfer.reps qKeys qIssue h s r))) +
      (advantage (scanJoint p S T U V root sel) +
        ((replayPassCount p limbs S T U V * s) * (2 / ((p256Order - 9 : Nat) : ENNReal)))) := by
  exact d.registered_joint_accountability ports p choose pre wallet S T U V fitI
    (fun t => d.projects_of_components ports p t (parts t)) qKeys qIssue h s r ht hx hb hs
    keyBound issueBound walletBound signBound sourceBound ν mass

end Deployment
end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime

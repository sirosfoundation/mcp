-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerDeploymentCost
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
variable (choose : Parameters → (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : Parameters → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : Parameters → State → Nonce → OracleComp (WalletClient honest) ByteArray)
set_option quotPrecheck false
local notation "sel" => (fun t => d.session t ports p choose pre wallet)
variable [SampleableType Nonce]

open IssuerBridge
variable (S T U V : Nat)

/-- Accountability for the original anonymous deployment. The issuer, request
and domain are installed from the same four SHA reads as in the stand-alone
presentation. Rejected setups and refused calls are retained. The reduction
term averages five named advantages over the original setup law. The
prior-hit and field prices also occur in searchCost, conservatively.
The ECDSA term is multi-user and uses the full signing log across replays. -/
theorem registered_joint_accountability
    (fitI : limbs * root.transfer.reps ≤ 65536)
    (projects : ∀ t, d.Projects t ports p)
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
  have search := d.search_bound ports p choose pre wallet S T U V fitI projects
    qKeys qIssue h s r ht hx hb hs keyBound issueBound walletBound signBound sourceBound ν mass
  have explain := d.unexplained_bound ports p choose pre wallet S T U V fitI projects
    qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound ν mass
  exact ⟨marginal p S T U V root sel, (joint_residual p S T U V root sel s signBound).trans
    (add_le_add (add_le_add search explain) le_rfl)⟩

/-- Resource statements for the named clients. The issuer's signing-query
allowance is separate from the pre-nonce public-query allowance. These
are oracle-call counts and do not estimate total time or coin usage. -/
theorem registered_joint_costs
    (qKeys qIssue h s r qSign : Nat)
    (keyBound : ∀ t pub, IsQueryBoundP (choose t pub) prefixHashQuery qKeys)
    (issueBound : ∀ t owners, IsQueryBoundP (pre t owners) issuePrefixHashQuery qIssue)
    (calls : ∀ t owners, IsQueryBoundP (pre t owners) (fun q => q.isRight = true) qSign)
    (walletBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk n wire, IsQueryBoundP ((sel t).source p pk (d.encode n).val wire) (fun _ => True) r) :
    let reads := limbs*root.transfer.reps+18+nativePaQueries p
    let passes := passCount p limbs S T U V
    (∀ pub, IsQueryBoundP (scanJoint p S T U V root sel pub)
        (fun q => nativeSignCost q = true) (passes*s) ∧
      IsQueryBoundP (scanJoint p S T U V root sel pub) (fun q => q.isRight = true)
        (4 + ((qKeys+qIssue)+(passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)+1))) ∧
    (∀ t keys initial pk,
      IsQueryBoundP (forger (sel t) p S T U V keys initial pk) (fun q => q.isRight = true) qSign ∧
      IsQueryBoundP (keyer (sel t) p S T U V keys initial pk) (fun q => q.isRight = true) qSign) := by
  intro reads passes
  constructor
  · intro pub
    exact scanJoint_budget p S T U V root sel s pub qKeys qIssue h r root.transfer.reps
      (fun _ => rfl) (fun t => keyBound t pub) (fun t _ => issueBound t) walletBound signBound sourceBound
  · intro t keys initial pk
    exact signing_budget (sel t) p S T U V keys initial pk qSign (fun _ => calls t)

end Deployment

end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime

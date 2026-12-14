-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerDeploymentReader
import AnonymousIssuerMissing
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

/-- Both the prior-hit and birthday terms include the initial four calls. -/
def searchCost (root : BbsEphRequest limbs N L) (p : Profile) (S T U V : Nat)
    (qKeys qIssue h s r ht hx hb hs : Nat) (ν : ENNReal) : ENNReal :=
    let qPre := qKeys + qIssue + 4
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := 4 + ((qKeys + qIssue + registeredSearchRowsSHA root p S T U V h s r) + registeredFieldB0Extra p U)
    registeredSearchSamplingLoss root p (3*h+s) (r+registeredSearchNativeReadCap root p)
      (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹)

/-- Search failure in the deployed client. All admission, address, nonce
and domain obligations reduce to the registered template, primitive
interpretation, actual source projection and the stated resource bounds. -/
theorem search_bound (S T U V : Nat)
    (fitI : limbs * root.transfer.reps ≤ 65536)
    (projects : ∀ t, d.Projects t ports p)
    (qKeys qIssue h s r ht hx hb hs : Nat)
    (keyBound : ∀ t pub, IsQueryBoundP (choose t pub) prefixHashQuery qKeys)
    (issueBound : ∀ t owners, IsQueryBoundP (pre t owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk n wire, IsQueryBoundP ((sel t).source p pk (d.encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (mass : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← experiment p S T U V root sel}[missing p S T U V sel z] ≤
      searchCost root p S T U V qKeys qIssue h s r ht hx hb hs ν := by
  refine missing_le root sel p S T U V (fun _ => rfl) fitI (fun t => readDeviceTail (d.spec t))
    ?_ (fun _ => d.injective) (fun _ _ _ _ => rfl) d.pairing d.bp2 qKeys qIssue h s r ht hx hb hs
    keyBound (fun t _ => issueBound t) walletBound signBound sourceBound
    (fun keys _ => d.admission ports p choose pre wallet S T U V fitI projects keys) ν mass
  intro t
  exact nativeCenterAddresses (d.spec t) d.pairing d.bp2 d.draw (d.key t) (d.sign t)
    (d.publicAt t) rfl d.nd (ports.other t) (ports.plugins t) (ports.ok t) (sel t).req

end Deployment

end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime

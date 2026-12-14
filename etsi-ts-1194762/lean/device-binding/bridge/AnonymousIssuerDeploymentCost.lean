-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerDeploymentSearch
import AnonymousIssuerJointPrice
import AnonymousIssuerFlagCosts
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
local notation "markers" => diagnostics p S T U V root sel

/-- Prior queries may overlap the registration, issuance, and original
verification. Both nonce tests and the fresh inner digest test see
the full trace, including the four registration reads. -/
def priorPrice (p : Profile) (qKeys qIssue h s r : Nat) (ν : ENNReal) : ENNReal :=
  let qPre := qKeys + qIssue + 4
  let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
  (qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
    (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))

def fieldPrice (root : BbsEphRequest limbs N L) (p : Profile) (S T U V qKeys qIssue h s r : Nat) : ENNReal :=
  let Q := 4 + ((qKeys + qIssue + registeredSearchRowsSHA root p S T U V h s r) + registeredFieldB0Extra p U)
  ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹)

theorem diagnostic_bounds
    (fitI : limbs * root.transfer.reps ≤ 65536)
    (qKeys qIssue h s r : Nat)
    (keyBound : ∀ t pub, IsQueryBoundP (choose t pub) prefixHashQuery qKeys)
    (issueBound : ∀ t owners, IsQueryBoundP (pre t owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk n wire, IsQueryBoundP ((sel t).source p pk (d.encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (mass : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← markers}[z.1 = true] ≤ priorPrice p qKeys qIssue h s r ν ∧
    Pr{let z ← markers}[z.2 = true] ≤ fieldPrice root p S T U V qKeys qIssue h s r := by
  constructor
  · unfold diagnostics
    apply prEvent_bind_le_of_forall_le
    intro keys
    apply prEvent_bind_le_of_forall_le_of_support
    intro a ha
    obtain ⟨ok,len,_⟩ := setupLaw_live root a ha
    let t := a.1.1
    have addr := nativeCenterAddresses (d.spec t) d.pairing d.bp2 d.draw (d.key t) (d.sign t)
      (d.publicAt t) rfl d.nd (ports.other t) (ports.plugins t) (ports.ok t) (sel t).req
    have charge := Staged.both_prior_le (sel t) p S T U V keys a.1.2 a.2 ok fitI
      (readDeviceTail (d.spec t)) addr d.injective (fun _ _ _ => rfl) d.pairing d.bp2
      qKeys qIssue h s r (keyBound t _) (fun _ => issueBound t) (walletBound t)
      (signBound t) (sourceBound t) ν mass
    rw [prEvent_map]
    simp only [len] at charge
    exact charge
  · unfold diagnostics
    apply prEvent_bind_le_of_forall_le
    intro keys
    have charge := Staged.both_field_le root sel p S T U V keys (fun _ => rfl)
      qKeys qIssue h s r (fun t => keyBound t _) (fun t _ => issueBound t) walletBound signBound sourceBound
    have eq : Prod.snd <$> (setupLaw root >>= fun a =>
        Prod.snd <$> both (sel a.1.1) p S T U V keys a.2 a.1.2) =
        (setupLaw root >>= fun a =>
          (fun z => z.2.2) <$> Staged.flags (sel a.1.1) p S T U V keys a.2 a.1.2) := by
      rw [map_bind]
      apply bind_congr
      intro a
      rw [Functor.map_map]
      rfl
    dsimp only at charge
    rw [← eq,prEvent_map] at charge
    exact charge

/-- All five reductions are averaged over the same sampled keys and setup
as the original experiment. No unexplained-return or diagnostic probability
is left as a hypothesis. -/
theorem unexplained_bound
    (fitI : limbs * root.transfer.reps ≤ 65536)
    (projects : ∀ t, d.Projects t ports p)
    (qKeys qIssue h s r : Nat)
    (keyBound : ∀ t pub, IsQueryBoundP (choose t pub) prefixHashQuery qKeys)
    (issueBound : ∀ t owners, IsQueryBoundP (pre t owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk n wire, IsQueryBoundP ((sel t).source p pk (d.encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (mass : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← experiment p S T U V root sel}[unexplained p S T U V sel z] ≤
      reductionPrice p S T U V root sel +
      ((priorPrice p qKeys qIssue h s r ν + fieldPrice root p S T U V qKeys qIssue h s r) +
        selectedPrice p S T U V limbs root.transfer.reps qKeys qIssue h s r) := by
  have flags := d.diagnostic_bounds ports p choose pre wallet S T U V fitI qKeys qIssue h s r
    keyBound issueBound walletBound signBound sourceBound ν mass
  refine le_trans (joint_unexplained p S T U V d ports choose pre wallet fitI ?_
    qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound)
    (add_le_add le_rfl (add_le_add (add_le_add flags.1 flags.2) le_rfl))
  intro a ha n H sh o kept facts accepted
  exact d.readback a.1.1 ports p choose pre wallet (projects _) n H sh o
    ((setupLaw_live root a ha).2.2 H kept) facts accepted

end Deployment

end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerSelectedBudget
import AnonymousIssuerJointScan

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

variable (root : BbsEphRequest limbs N L)
variable (select : Parameters → Session L limbs N honest controlled Nonce State)

noncomputable def avg {B : Type} (draw : ProbComp B) (cost : B → ENNReal) : ENNReal :=
  let _ : MeasurableSpace B := ⊤
  ∫⁻ x, cost x ∂𝒟[draw]

private theorem average {B A : Type} (draw : ProbComp B)
    (out : B → ProbComp A) (miss : A → Prop)
    (pair : B → ProbComp (Bool × Bool)) (sel : B → ProbComp Bool)
    (price : B → ENNReal)
    (point : ∀ b ∈ support draw, Pr{let z ← out b}[miss z] ≤ price b +
      ((Pr{let z ← pair b}[z.1 = true] + Pr{let z ← pair b}[z.2 = true]) +
        Pr{let z ← sel b}[z = true])) :
    Pr{let z ← draw >>= out}[miss z] ≤ avg draw price +
      ((Pr{let z ← draw >>= pair}[z.1 = true] + Pr{let z ← draw >>= pair}[z.2 = true]) +
        Pr{let z ← draw >>= sel}[z = true]) := by
  let _ : MeasurableSpace B := ⊤
  simp only [prEvent_bind_eq_lintegral_of_discrete, avg]
  refine (MeasureTheory.lintegral_mono_ae (ae_evalDist_of_forall_mem_support draw point)).trans ?_
  rw [MeasureTheory.lintegral_add_left (by intro a _; exact trivial),
      MeasureTheory.lintegral_add_left (by intro a _; exact trivial),
      MeasureTheory.lintegral_add_left (by intro a _; exact trivial)]

/-- The expected five explicit reduction advantages over the very same
distribution of keys and registration as the attack. -/
noncomputable def reductionPrice : ENNReal :=
  avg (sampleHonestKeys honest) fun ks =>
    avg (setupLaw root) fun a => reductions (select a.1.1) p S T U V ks a.2

/-- Two diagnostics in the actual experiment, registering on the
physical table and extending that same table for both flags. -/
noncomputable def diagnostics : ProbComp (Bool × Bool) := do
  let ks ← sampleHonestKeys honest
  let a ← setupLaw root
  Prod.snd <$> both (select a.1.1) p S T U V ks a.2 a.1.2

variable {root : BbsEphRequest limbs N L}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (d : Deployment root Nonce GT) (ports : d.PortsFor)
variable (choose : Parameters → (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : Parameters → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : Parameters → State → Nonce → OracleComp (WalletClient honest) ByteArray)
set_option quotPrecheck false
local notation "deploy" => (fun t => d.session t ports p choose pre wallet)
local notation "marker" => diagnostics p S T U V root deploy

/-- The full unexplained probability including setup aborts and refused
issuance calls. No conditioning on installation, acceptance, or a fresh
digest is used. T0 is discharged by the deployed issuer key law. -/
theorem joint_unexplained (fit : limbs*root.transfer.reps ≤ 65536)
    (readback : ∀ a ∈ support (setupLaw root), Readback p d a.1.1 ports choose pre wallet a.1.2)
    (qKeys qIssue h s r : Nat)
    (keyBound : ∀ t pub, IsQueryBoundP (choose t pub) prefixHashQuery qKeys)
    (issueBound : ∀ t owners, IsQueryBoundP (pre t owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP (wallet t st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk (n : Nonce) wire,
      IsQueryBoundP ((deploy t).source p pk ((deploy t).encode n).val wire) (fun _ => True) r) :
    Pr{let z ← experiment p S T U V root deploy}[unexplained p S T U V deploy z] ≤
      reductionPrice p S T U V root deploy +
      ((Pr{let z ← marker}[z.1 = true] + Pr{let z ← marker}[z.2 = true]) +
       selectedPrice p S T U V limbs root.transfer.reps qKeys qIssue h s r) := by
  let sel := fun (ks : Fin honest → EnrollmentSecret) =>
    setupLaw root >>= fun a => selected (deploy a.1.1) p S T U V ks a.2
  have third : Pr{let z ← sampleHonestKeys honest >>= sel}[z = true] ≤
      selectedPrice p S T U V limbs root.transfer.reps qKeys qIssue h s r := by
    apply prEvent_bind_le_of_forall_le
    intro ks
    exact selected_le p S T U V ks root deploy qKeys qIssue h s r root.transfer.reps
      (fun _ => rfl) (fun t => keyBound t _) (fun t _ => issueBound t) walletBound signBound sourceBound
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl third))
  rw [experiment_setup]
  unfold reductionPrice diagnostics sel
  apply average
  intro ks _
  apply average
  intro a ha
  have ok := (setupLaw_live root a ha).1
  simp only [bind_pure_comp, prEvent_map]
  exact residual_at_cache p S T U V ks a.2 d a.1.1 ports choose pre wallet fit a.1.2 ok (readback a ha)

end IssuerBridge
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime

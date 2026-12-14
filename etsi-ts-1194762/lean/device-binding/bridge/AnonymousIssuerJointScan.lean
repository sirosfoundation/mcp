-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerJointClients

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


variable {honest controlled : Nat} {Nonce State : Type}
variable (p : Profile) (S T U V : Nat) (root : BbsEphRequest limbs N L)
variable (select : Parameters → Session L limbs N honest controlled Nonce State)

def freshJoint (z : History select) : Prop := fresh (select z.1) p S T U V z.2

def missing (z : History select) : Prop :=
  let b := select z.1
  ∃ e, z.2.1 = some e ∧ e.original.Accepts ∧
    ¬completePartners b.spec b.I b.schema p b.valid S T U V b.check e

def unexplained (z : History select) : Prop :=
  let b := select z.1
  completedButUnexplained b.spec b.I b.v b.schema b.encode p b.valid S T U V b.check z.2

def failed (z : History select) : Prop :=
  let b := select z.1
  ∃ e, z.2.1 = some e ∧ (registeredAccountabilityOutput b.spec b.I b.v b.schema
    (fun n => (b.encode n).val) p b.valid S T U V (fun _ _ => b.check) e).failure b.spec b.I

theorem failed_split (z : History select) (bad : failed p S T U V select z) :
    (missing p S T U V select z ∨ unexplained p S T U V select z) ∨
      freshJoint p S T U V select z := by
  let b := select z.1
  obtain ⟨e,he,bad⟩ := bad
  by_cases good : completePartners b.spec b.I b.schema p b.valid S T U V b.check e
  · rcases bad with miss | ⟨w,ret,h⟩
    · exact Or.inl (Or.inr ⟨e,he,good,miss⟩)
    · exact Or.inr ⟨e,w,he,good,ret,h⟩
  · refine Or.inl (Or.inl ⟨e,he,?_,good⟩)
    rcases bad with miss | ⟨w,_,view,entry,i,expl,_,_⟩
    · exact miss.1
    · unfold Original.Accepts
      have retained : e.original.accepted = some view := expl.retained
      rw [retained]
      rfl

variable [SampleableType Nonce] (s : Nat)
local notation "eps" => ((replayPassCount p limbs S T U V * s) * (2 / ((p256Order - 9 : Nat) : ENNReal)))

theorem freshJoint_fixed (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (budget : ∀ t st n, IsQueryBoundP ((select t).wallet st n)
      (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let z ← simulateQ (Signing.Table.fixed sha) (physical p S T U V root select keys)}[
        freshJoint p S T U V select z] ≤
      Pr{let won ← (simulateQ (Signing.Table.fixed sha)
        (trial keys (scanJoint p S T U V root select)))}[won = true] + eps := by
  rw [physical_fixed,prEvent_map,scanJoint_fixed]
  let t := atTable root (sha ∘ replayAddress 0)
  let c := select t
  have c1 := returnedPhysicalFresh_jointTrial c.spec c.I c.v c.parsed c.req c.source c.schema
    c.choose c.pre c.wallet c.encode p c.valid S T U V c.check keys sha
  have c2 := registeredReplayClient_fixedCollision c.spec c.I c.v c.parsed c.req c.source
    c.schema c.choose c.pre c.wallet (fun n => (c.encode n).val) p S T U V s keys sha (budget t)
  refine le_trans ?_ (add_le_add c1 c2)
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono_of_support
  exact fun z _ hf => completedHonestFresh_returnedFresh_or_point c.spec c.I c.v c.schema c.encode
    p c.valid S T U V c.check z hf

theorem freshJoint_le (budget : ∀ t st n, IsQueryBoundP ((select t).wallet st n)
      (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let z ← experiment p S T U V root select}[freshJoint p S T U V select z] ≤
      advantage (scanJoint p S T U V root select) + eps := by
  unfold advantage game MultiUser.program experiment
  rw [tableRun_liftComp_bind]
  apply prEvent_bind_le_add
  intro keys
  apply tableRun_le_add_of_fixed
  intro sha
  exact freshJoint_fixed p S T U V root select s keys sha budget

/-- The scan and point terms apply to the jointly initialized experiment.
The search and issuer-side events on this same law are left explicit.
This theorem does not port empty-cache reductions to a conditioned table. -/
theorem joint_residual (budget : ∀ t st n, IsQueryBoundP ((select t).wallet st n)
      (fun q => baseCost Sum.isRight q = true) s) :
    let E := experiment p S T U V root select
    Pr{let z ← E}[failed p S T U V select z] ≤
      (Pr{let z ← E}[missing p S T U V select z] + Pr{let z ← E}[unexplained p S T U V select z]) +
      (advantage (scanJoint p S T U V root select) + eps) := by
  intro E
  refine le_trans ?_ (add_le_add (prEvent_or_le E _ _) (freshJoint_le p S T U V root select s budget))
  refine le_trans ?_ (prEvent_or_le E _ _)
  exact prEvent_mono_of_support E _ _ (fun z _ h => failed_split p S T U V select z h)

/-- Four additional public SHA reads. They include one request naming reply
and all three XMD blocks. They incur no signer call or replay pass. -/
theorem scanJoint_budget (pub : Fin honest → PublicKey)
    (qKeys qIssue h r reps : Nat)
    (shape : ∀ t, (select t).spec.transfer.reps = reps)
    (keyBound : ∀ t, IsQueryBoundP ((select t).choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ t pk owners, IsQueryBoundP ((select t).pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP ((select t).wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP ((select t).wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk (n : Nonce) wire,
      IsQueryBoundP ((select t).source p pk ((select t).encode n).val wire) (fun _ => True) r) :
    let reads := limbs*reps+18+nativePaQueries p
    IsQueryBoundP (scanJoint p S T U V root select pub)
      (fun q => nativeSignCost q = true) (passCount p limbs S T U V * s) ∧
    IsQueryBoundP (scanJoint p S T U V root select pub) (fun q => q.isRight = true)
      (4 + ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)+1)) := by
  intro reads
  have aux (t : Parameters) :=
    let b := select t
    returnedScanClient_budgets b.spec b.I b.v b.parsed b.req b.source b.schema b.choose
      b.pre b.wallet b.encode p b.valid S T U V b.check pub qKeys qIssue h s r
      (keyBound t) (issueBound t) (walletBound t) (signBound t) (sourceBound t)
  constructor
  · rw [← Nat.zero_add (passCount p limbs S T U V * s)]
    exact isQueryBoundP_bind (prefixReads_budget _).1 (fun t _ => (aux t).1)
  · apply isQueryBoundP_bind (prefixReads_budget _).2
    intro t _
    have bound := (aux t).2
    rw [shape t] at bound
    exact bound

end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerConditional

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
local notation "Pub" => (honestPublicKey ∘ keys)

noncomputable def candidates : OracleComp Raw (List SelectedComparison) := do
  let a ← setupRaw root
  let x := select a.1
  let z ← MultiUser.run keys (play x p S T U V Pub) (fun _ => [])
  pure (registeredComparisonList x.spec x.I x.v x.parsed x.schema
      (fun n => (x.encode n).val) p x.valid S T U V (fun _ _ => x.check) z.1)

/-- The comparison reads run on the table that produced the layout. -/
theorem selected_after :
    (setupLaw root >>= fun a => selected (select a.1.1) p S T U V keys a.2) =
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (candidates p S T U V keys root select >>= checkSelectedComparisons) (fun _ => none) := by
  simp only [candidates, bind_assoc, pure_bind, selected, setupLaw, Signing.Table.run,runPublic,
    simulateQ_bind,StateT.run_bind,map_bind]

noncomputable def selectedPrice (limbs reps : Nat) (qKeys qIssue h s r : Nat) : ENNReal :=
  let reads := limbs*reps+18+nativePaQueries p
  let passes := passCount p limbs S T U V
  let m := 3+2*limbs+3*Fintype.card (Option (PARoles p))
  let Q := 4 + (((qKeys+qIssue)+(passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U))+passes*s)+4*m
  ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹)

/-- T3. The four setup reads contribute to the total query count.
The comparison list is selected adaptively in the original experiment. -/
theorem selected_le (qKeys qIssue h s r reps : Nat)
    (shape : ∀ t, (select t).spec.transfer.reps = reps)
    (keyBound : ∀ t, IsQueryBoundP ((select t).choose Pub) prefixHashQuery qKeys)
    (issueBound : ∀ t pk owners, IsQueryBoundP ((select t).pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ t st n, IsQueryBoundP ((select t).wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ t st n, IsQueryBoundP ((select t).wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ t pk (n : Nonce) wire,
      IsQueryBoundP ((select t).source p pk ((select t).encode n).val wire) (fun _ => True) r) :
    Pr{let hit ← setupLaw root >>= fun a => selected (select a.1.1) p S T U V keys a.2}[hit = true] ≤
      selectedPrice p S T U V limbs reps qKeys qIssue h s r := by
  rw [selected_after]
  let reads := limbs*reps+18+nativePaQueries p
  let passes := passCount p limbs S T U V
  let m := 3+2*limbs+3*Fintype.card (Option (PARoles p))
  let q := ((qKeys+qIssue)+(passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U))+passes*s
  refine selectedComparisons_birthday _ id (4+q) m ?_ ?_
  · unfold candidates
    refine isQueryBoundP_bind ?_ ?_
    · apply IsQueryBoundP.of_imp _ (setupRaw_budget root)
      intro a ha
      cases a <;> simp_all [rawShaQuery]
    · intro a _
      let t := a.1
      let x := select t
      have sha := registeredReplayClient_shaBudget_encoded x.spec x.I x.v x.parsed x.req x.source x.schema x.choose x.pre x.wallet
        x.encode p S T U V Pub qKeys qIssue h s r (keyBound t) (issueBound t) (walletBound t) (signBound t) (sourceBound t)
      have sigs := registeredReplayClient_signBudget x.spec x.I x.schema x.v x.parsed x.req x.source x.choose x.pre x.wallet
        (fun n => (x.encode n).val) p S T U V Pub s (signBound t)
      have rawCost := run_challengerShaBudget keys _ (fun _ => []) _ _ sha sigs
      have eq : x.spec.transfer.reps = reps := shape t
      rw [eq] at rawCost
      rw [← Nat.add_zero q]
      refine isQueryBoundP_bind ?_ (fun _ _ => isQueryBoundP_pure _ _ 0)
      apply IsQueryBoundP.of_imp _ rawCost
      intro a ha
      cases a <;> simp_all [rawShaQuery]
  · intro z hz
    unfold candidates at hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨a, _, hz⟩ := hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨u, _, hz⟩ := hz
    rw [mem_support_pure_iff] at hz
    subst z
    let x := select a.1
    exact registeredComparisonList_length x.spec x.I x.v x.parsed x.schema (fun n => (x.encode n).val)
      p x.valid S T U V (fun _ _ => x.check) u.1
end IssuerBridge
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchSelectedCollisions
namespace DeviceBinding.AnonymousEnrollment.Search
open Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open MultiUser MultiUser.DigestSigning OracleComp OracleSpec AcceptedTranscript Rewinding
open Signing.ReplayAuxiliary
open scoped Classical
set_option maxHeartbeats 1500000

def SelectedComparison.resolve (q : SelectedComparison) : OracleComp Raw (ByteArray × ByteArray) :=
  match q with
  | .plain x y => pure (x,y)
  | .outer x y a b => do
    let hx ← raw (replayAddress 0 x)
    let hy ← raw (replayAddress 0 y)
    pure (bindingAddress hx a,bindingAddress hy b)

def comparisonPairs : List SelectedComparison → OracleComp Raw (List (ByteArray × ByteArray))
  | [] => pure []
  | q :: qs => do
    let pair ← q.resolve
    List.cons pair <$> comparisonPairs qs

private theorem comparisonPairs_length (qs : List SelectedComparison) (pairs : List (ByteArray × ByteArray))
    (seen : pairs ∈ support (comparisonPairs qs)) : pairs.length = qs.length := by
  induction qs generalizing pairs with
  | nil => simpa [comparisonPairs] using congrArg List.length (by simpa [comparisonPairs] using seen : pairs = [])
  | cons q qs ih =>
    rw [comparisonPairs,mem_support_bind_iff] at seen
    obtain ⟨pair,_,h⟩ := seen
    rw [support_map] at h
    obtain ⟨rest,mem,rfl⟩ := h
    simp [ih rest mem]

private theorem comparisonPairs_budget (qs : List SelectedComparison) :
    IsQueryBoundP (comparisonPairs qs) rawShaQuery (2 * qs.length) := by
  have one (k : ByteArray) : IsQueryBoundP (raw k) rawShaQuery 1 :=
    (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  have two (q : SelectedComparison) : IsQueryBoundP q.resolve rawShaQuery 2 := by
    cases q with
    | plain => exact isQueryBoundP_pure _ _ _
    | outer x y a b => exact isQueryBoundP_bind (one _) (fun _ _ =>
        isQueryBoundP_bind (one _) (fun _ _ => isQueryBoundP_pure _ _ 0))
  induction qs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons q qs ih =>
    rw [comparisonPairs, List.length_cons, show 2 * (qs.length + 1) = 2 + 2 * qs.length by omega]
    exact isQueryBoundP_bind (two q) (fun _ _ => (isQueryBoundP_map_iff ..).2 ih)

private theorem comparisonPairs_range {reps T U V : Nat} (qs : List SelectedComparison) :
    IsQueryBoundP (comparisonPairs qs) (ReplayTable.outsideImage (basePoolEmbedding reps T U V)) 0 := by
  let charge := ReplayTable.outsideImage (basePoolEmbedding reps T U V)
  have one (k : ByteArray) : IsQueryBoundP (raw (replayAddress 0 k)) charge 0 :=
    (isQueryBoundP_query_iff _ _ 0).2 (fun h => (h ⟨.inl k,rfl⟩).elim)
  have two (q : SelectedComparison) : IsQueryBoundP q.resolve charge 0 := by
    cases q with
    | plain => exact isQueryBoundP_pure _ _ _
    | outer x y a b => exact isQueryBoundP_bind (m := 0) (one _) (fun _ _ =>
        isQueryBoundP_bind (m := 0) (one _) (fun _ _ => isQueryBoundP_pure _ _ 0))
  induction qs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons q qs ih => exact isQueryBoundP_bind (m := 0) (two q) (fun _ _ => (isQueryBoundP_map_iff ..).2 ih)

private theorem comparisonPairs_fixed (H : ByteArray → BindingDigest) (qs : List SelectedComparison) :
    simulateQ (Signing.Table.fixed H) (comparisonPairs qs) =
      pure (qs.map (fun q => q.inputs (H ∘ replayAddress 0))) := by
  have resolve (q : SelectedComparison) : simulateQ (Signing.Table.fixed H) q.resolve =
      pure (q.inputs (H ∘ replayAddress 0)) := by
    cases q <;> simp [SelectedComparison.resolve,SelectedComparison.inputs,raw,Signing.Table.fixed]
  induction qs with
  | nil => simp [comparisonPairs]
  | cons q qs ih => simp [comparisonPairs,resolve,ih]

/-- Postprocess the selected rows using only ordinary reads of the public
table. The address of an outer digest is computed from its real inner read. -/
def checkSelectedComparisons (qs : List SelectedComparison) : OracleComp Raw Bool :=
  comparisonPairs qs >>= readFieldB0Pairs

theorem checkSelectedComparisons_fixed (H : ByteArray → BindingDigest) (qs : List SelectedComparison) :
    simulateQ (Signing.Table.fixed H) (checkSelectedComparisons qs) =
      pure (fieldB0Hit (H ∘ replayAddress 0) (qs.map (fun q => q.inputs (H ∘ replayAddress 0)))) := by
  simp [checkSelectedComparisons,comparisonPairs_fixed,readFieldB0Pairs_fixed]

theorem checkSelectedComparisons_budget (qs : List SelectedComparison) :
    IsQueryBoundP (checkSelectedComparisons qs) rawShaQuery (4*qs.length) := by
  rw [show 4*qs.length = 2*qs.length + 2*qs.length by omega]
  exact isQueryBoundP_bind (comparisonPairs_budget qs) (fun pairs h =>
    (comparisonPairs_length qs pairs h) ▸ readFieldB0Pairs_budget pairs)

theorem checkSelectedComparisons_range {reps T U V : Nat} (qs : List SelectedComparison) :
    IsQueryBoundP (checkSelectedComparisons qs) (ReplayTable.outsideImage (basePoolEmbedding reps T U V)) 0 :=
  isQueryBoundP_bind (m := 0) (comparisonPairs_range qs) (fun cells _ => readFieldB0Pairs_range cells)

private theorem checkSelectedComparisons_collision (qs : List SelectedComparison)
    (initial : Cache) (z : Bool × Cache) (seen : z ∈ support (runPublic (checkSelectedComparisons qs) initial))
    (hit : z.1 = true) : RepresentativeCacheCollision z.2 := by
  have bindLaw : runPublic (checkSelectedComparisons qs) initial =
      (runPublic (comparisonPairs qs) initial >>= fun w => runPublic (readFieldB0Pairs w.1) w.2) := by
    simp [checkSelectedComparisons,runPublic,simulateQ_bind,StateT.run_bind]
  rw [bindLaw,mem_support_bind_iff] at seen
  obtain ⟨prior,_,hlast⟩ := seen
  exact readFieldB0Pairs_collision _ _ z hlast hit

/-- All previous SHA queries, including those made by the signer, enter the
same birthday bound. Only the comparison list of the returned output is read. -/
theorem selectedComparisons_birthday {A : Type} (P : OracleComp Raw A) (qs : A → List SelectedComparison)
    (q m : Nat) (budget : IsQueryBoundP P rawShaQuery q) (size : ∀ a ∈ support P, (qs a).length ≤ m) :
    let Q := q + 4*m
    Pr{let z ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (P >>= fun a => checkSelectedComparisons (qs a)) (fun _ => none))}[z = true] ≤
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro Q
  let full := P >>= fun a => checkSelectedComparisons (qs a)
  have cost : IsQueryBoundP full rawShaQuery Q := isQueryBoundP_bind budget (fun a ha =>
    (checkSelectedComparisons_budget _).mono (Nat.mul_le_mul_left 4 (size a ha)))
  change Pr{let z ← (Prod.fst <$> runPublic full (fun _ => none))}[z = true] ≤ _
  rw [prEvent_map]
  apply (prEvent_mono_of_support _ _ _ (fun z hz h => ?_)).trans
    (ordinarySha_representative_birthday _ Q (distinctShaBudget_of_rawCount _ _ cost ∅))
  have bindLaw : runPublic full (fun _ => none) = (runPublic P (fun _ => none) >>= fun a =>
      runPublic (checkSelectedComparisons (qs a.1)) a.2) := by
    simp [full,runPublic,simulateQ_bind,StateT.run_bind]
  rw [bindLaw,mem_support_bind_iff] at hz
  obtain ⟨prior,_,hnext⟩ := hz
  exact checkSelectedComparisons_collision _ _ z hnext h

variable {L limbs N : Nat} (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

theorem selectedChecks_detect (p : Profile) (s : SelectedViews Obs limbs (PARoles p)) (bbs : Obs)
    (H : ByteArray → BindingDigest)
    (bad : selectedCollision base.pedersen v (scheduledRound p) (H ∘ replayAddress 0) parsed s ∨
      collideAt (H ∘ replayAddress 0) (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v s.original)) :
    simulateQ (Signing.Table.fixed H) (checkSelectedComparisons (selectedComparisons base I v parsed p s bbs)) = pure true := by
  obtain ⟨c,mem,hit⟩ := selectedComparisons_detect base I v parsed p s bbs (H ∘ replayAddress 0) bad
  rw [checkSelectedComparisons_fixed]
  have yes : fieldB0Hit (H ∘ replayAddress 0) ((selectedComparisons base I v parsed p s bbs).map
      (fun z => z.inputs (H ∘ replayAddress 0))) = true := List.any_eq_true.mpr
    ⟨_,List.mem_map.mpr ⟨c,mem,rfl⟩,decide_eq_true hit⟩
  rw [yes]

end DeviceBinding.AnonymousEnrollment.Search

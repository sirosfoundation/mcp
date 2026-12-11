-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchReplayRows
import DeviceBinding.AnonymousSearchCandidateTests

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials
variable {A : Type} {limbs S T U V N : Nat}
local notation "Ix" => PhaseIndex limbs S T U V
set_option exponentiation.threshold 1024

set_option synthInstance.maxSize 1024 in
private instance phaseDecEq : DecidableEq (PhaseIndex limbs S T U V) := by
  unfold PhaseIndex
  infer_instance

/-- Look up a single public trial in the tagged physical rows. The complete
row is retained, including any physical per-key history carried by the row. -/
def phaseRow (q : PhaseIndex limbs S T U V) : List (PhaseIndex limbs S T U V × A) → Option A
  | [] => none
  | (j,z) :: rows => if j = q then some z else phaseRow q rows

private theorem phaseRow_map (F : PhaseIndex limbs S T U V → A) (q : Ix) (js : List Ix)
    (mem : q ∈ js) : phaseRow q (js.map fun j => (j,F j)) = some (F q) := by
  induction js with
  | nil => cases mem
  | cons j js ih =>
    by_cases h : j = q
    · simp [phaseRow,h]
    · simp only [List.mem_cons] at mem
      simpa only [List.map_cons,phaseRow,ite_eq_right h] using ih (mem.resolve_left (Ne.symm h))

/-- Select the earliest successful designated trial from complete chronological
physical rows. Returning its bounded index makes duplicate replacement words
unambiguous. -/
def nativeTrial (jobs : Fin N → PhaseIndex limbs S T U V) (accept : A → Bool)
    (rows : List (PhaseIndex limbs S T U V × A)) : Option (Fin N × A) :=
  let get := fun i => phaseRow (jobs i) rows
  (firstPassing (fun i => (get i).any accept) id).bind fun i => (get i).map fun row => (i,row)

theorem nativeTrial_exact (F : PhaseIndex limbs S T U V → A) (center : A → Option Center)
    (p : Profile) (c : Center) (hit : center (F (.inl ())) = some c)
    (jobs : Fin N → Ix) (present : ∀ i, jobs i ∈ choices p S T U V c) (accept : A → Bool) :
    let count := (choices (limbs := limbs) p S T U V c).length+1
    let rows := evalCollect F (selectOriginal center p S T U V) count 0 []
    nativeTrial jobs accept (taggedRows p c rows) =
      (firstPassing (fun i => accept (F (jobs i))) id).map (fun i => (i,F (jobs i))) := by
  intro count rows
  have one (i) : phaseRow (jobs i) (taggedRows p c rows) = some (F (jobs i)) := by
    rw [show taggedRows p c rows = _ from taggedRows_exact F center p c hit]
    exact phaseRow_map F _ _ (present i)
  unfold nativeTrial
  simp only [one,Option.any_some]
  cases firstPassing (fun i => accept (F (jobs i))) id <;> rfl

theorem firstIndex_word {W : Type} (xs : Fin N → W) (test : W → Bool) :
    (firstPassing (fun i => test (xs i)) id).map xs = firstPassing test xs := by
  unfold firstPassing
  rw [show List.ofFn xs = (List.ofFn (id : Fin N → Fin N)).map xs by simp]
  exact (List.find?_map (f := xs) (p := test)).symm

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {A : Type} {L limbs coreCount S T U V honest : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
local notation "Ix" => PhaseIndex limbs S T U V
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp (MultiUser.Ports honest) ByteArray)
variable (tape : TapeState) (reply : DigestReplies honest) (reads : List PrefixHashRead)
variable (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U)

/-- Inspect exactly the phase rows designated for the requested limb of the
retained original center. The output contains the original complete native row. -/
def nativeTransfer (c : Center) (a : Obs) (j : Fin limbs) (view : A → Option Obs) (rows : List A) : Option (Fin T × A) :=
  nativeTrial (fun i => (.inr (.inr (.inl (c.binding,j,i))) : PhaseIndex limbs S T U V))
    (fun z => transferMatch base p fits check a j (view z)) (taggedRows p c rows)

/-- Inspect the link or one designated separate-PA round in public order. -/
def nativeField (c : Center) (a : Obs) (role : Option (PARoles p)) (view : A → Option Obs) (rows : List A) : Option (Fin U × A) :=
  nativeTrial (fun i => (.inr (.inr (.inr (.inl (c.binding,role.map (scheduledRound p),i)))) : PhaseIndex limbs S T U V))
    (fun z => fieldMatch base p fits check a role (view z)) (taggedRows p c rows)

include indexFits in
/-- Each complete retained row is returned at the very first analytic passing
index, even if a replacement word appears at several trial indices. -/
theorem nativeTransfer_index (report : PhaseIndex limbs S T U V → A) (project : A → Option Obs)
    (center : A → Option Center) (c : Center) (a : Obs) (j : Fin limbs)
    (accepted : center (report (.inl ())) = some c) (root : c.binding = a.binding) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA cache outside
    let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
    let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) ext raw s
    let q := fun i : Fin T => (.inr (.inr (.inl (c.binding,j,i))) : PhaseIndex limbs S T U V)
    let rows := evalCollect report (selectOriginal center p S T U V) ((choices (limbs := limbs) p S T U V c).length+1) 0 []
    F w = some a → (∀ i : Fin base.transfer.reps, cache (transferAddress a.binding j i) = none) →
    (∀ i, project (report (q i)) = F (transferWorld w c.binding j (xs.1 i))) →
    nativeTransfer (S := S) (U := U) (V := V) base p fits check c a j project rows =
      (firstPassing (fun i => transferTest fits F (fun z => z.any check) parsedRoot w j (xs.1 i)) id).map
        (fun i => (i,report (q i))) := by
  intro cache ext raw F q rows orig free observed
  have law := nativeTrial_exact report center p c accepted q (mem_transferChoice p c j)
    (fun z => transferMatch base p fits check a j (project z))
  dsimp only at law
  change nativeTrial q _ (taggedRows p c rows) = _
  rw [law]
  congr 2
  funext i
  rw [observed,root]
  exact transferMatch_eq base I v parsed req source p pk nonce shake wallet tape reply reads fits indexFits outside check s w a j _ orig free

include indexFits in
/-- The selected native link/PA row is the earliest analytic passing index,
or one actual designated trial contains a specific original B0 collision. -/
theorem nativeField_index (report : PhaseIndex limbs S T U V → A) (project : A → Option Obs)
    (center : A → Option Center) (c : Center) (a : Obs) (role : Option (PARoles p))
    (accepted : center (report (.inl ())) = some c) (root : c.binding = a.binding) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA cache outside
    let rem := bbsOutside ext s
    let table := fillSHA cache (sha rem w)
    let r := role.map (scheduledRound p)
    let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
    let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) ext raw s
    let q := fun i : Fin U => (.inr (.inr (.inr (.inl (c.binding,r,i)))) : PhaseIndex limbs S T U V)
    let rows := evalCollect report (selectOriginal center p S T U V) ((choices (limbs := limbs) p S T U V c).length+1) 0 []
    F w = some a → cache (firstAddress table (roleInput r a.binding) (roleDST r)) = none →
    (∀ i, project (report (q i)) = F (fieldWorld rem w c.binding r (xs.2 i))) →
    nativeField (S := S) (T := T) (V := V) base p fits check c a role project rows =
      (firstPassing (fun i => roleTest rem F (fun z => z.any check) parsedRoot w r (xs.2 i)) id).map
        (fun i => (i,report (q i))) ∨
      ∃ i b, project (report (q i)) = some b ∧ collideAt table (b0Key (roleInput r a.binding) (roleDST r))
        (b0Key (roleInput r b.binding) (roleDST r)) := by
  classical
  intro cache ext rem table r raw F q rows orig free observed
  by_cases coll : ∃ i b, project (report (q i)) = some b ∧ collideAt table (b0Key (roleInput r a.binding) (roleDST r))
      (b0Key (roleInput r b.binding) (roleDST r))
  · exact Or.inr coll
  left
  have law := nativeTrial_exact report center p c accepted q (mem_fieldChoice p c role)
    (fun z => fieldMatch base p fits check a role (project z))
  dsimp only at law
  change nativeTrial q _ (taggedRows p c rows) = _
  rw [law]
  congr 2
  funext i
  have identify := observed i
  rw [root] at identify
  have trial := fieldMatch_eq_or_collision base I v parsed req source p pk nonce shake wallet tape reply reads fits indexFits outside check s w
    a role (xs.2 i) orig free
  rw [identify]
  exact trial.resolve_right (fun ⟨b,hit,obs⟩ => coll ⟨i,b,identify.trans hit,obs⟩)

end DeviceBinding.AnonymousEnrollment.Search

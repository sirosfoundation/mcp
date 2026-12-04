-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsPublicExecution
import DeviceBinding.AuxiliarySelectedAnchors

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials

/-- A trial can override selected SHA cells. Every other lookup, including a signing digest,
is forwarded to the one original public table. -/
def trialPort (override : ByteArray → Option BindingDigest) : QueryImpl RawSHA (OracleComp RawSHA) :=
  fun k => match override k with
  | none => RawSHA.query k
  | some d => pure d

theorem trialPort_exact {A : Type} (P : OracleComp RawSHA A) (override : ByteArray → Option BindingDigest)
    (table : ByteArray → BindingDigest) :
    run (simulateQ (trialPort override) P) table = run P (fun k => (override k).getD (table k)) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind k next ih =>
    cases h : override k with
    | none => simpa [run,trialPort,simulateQ_bind,simulateQ_spec_query,h] using ih (table k)
    | some d => simpa [run,trialPort,simulateQ_bind,simulateQ_spec_query,h] using ih d

theorem trialPort_budget {A : Type} (P : OracleComp RawSHA A) (override : ByteArray → Option BindingDigest)
    (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (simulateQ (trialPort override) P) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure _ => simp
  | query_bind k next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [simulateQ_bind,simulateQ_spec_query,trialPort]
    split
    · rw [isQueryBoundP_query_bind_iff]
      exact ⟨budget.1,fun v => ih _ _ (budget.2 v)⟩
    · simp only [pure_bind]
      exact (ih _ _ (budget.2 _)).mono (by simp)

def transferOverride {limbs reps : Nat} (root : BindingDigest) (j : Fin limbs) (word : TransferBlock reps)
    (k : ByteArray) : Option BindingDigest := do
  let (d,l,t) ← readTransfer limbs reps k
  if (d,l) = (root,j) then some (word t) else none

private theorem transferOverride_exact {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (w : World limbs reps) (d : BindingDigest) (j : Fin limbs) (word : TransferBlock reps) :
    (fun k => (transferOverride d j word k).getD (sha outside w k)) =
      sha outside (transferWorld w d j word) := by
  funext k
  cases h : readTransfer limbs reps k with
  | none => simp [transferOverride,sha,joined,transferWorld,h]
  | some site =>
    obtain ⟨d',j',t⟩ := site
    by_cases same : (d',j') = (d,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      simp [transferOverride,sha,joined,transferWorld,h]
    · have diff : ¬(d' = d ∧ j' = j) := fun ⟨a,b⟩ => same (Prod.ext a b)
      simp [transferOverride,sha,joined,transferWorld,h,same,diff,Function.update_of_ne]

private def fieldOverride (key : ByteArray) (word : BindingDigest) (k : ByteArray) :=
  if k = key then some word else none

private theorem fieldOverride_exact {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (w : World limbs reps) (d : BindingDigest)
    (r : Option SMRound) (word : BindingDigest) :
    (fun k => (fieldOverride (firstAddress (sha outside w) (roleInput r d) (roleDST r)) word k).getD (sha outside w k)) =
      sha outside (fieldWorld outside w d r word) := by
  rw [show sha outside (fieldWorld outside w d r word) = _ from
    fill_at_address fits outside w r (roleInput r d) word]
  funext k
  by_cases eq : k = firstAddress (sha outside w) (roleInput r d) (roleDST r)
  · subst k
    simp [fieldOverride]
  · simp [fieldOverride,eq,Function.update_of_ne]

/-- Three ways in which the registered schedule obtains a device partner observation. -/
inductive TrialRole (limbs reps : Nat) where
  | physical
  | transfer (j : Fin limbs) (word : TransferBlock reps)
  | field (r : Option SMRound) (word : BindingDigest)

/-- Run the signed report client on its original tape, and return the indicated trial partner.
The physical SHAKE replay is already contained in the original report. -/
def deviceTrialViews {A : Type} {limbs reps : Nat} (P : OracleComp RawSHA (PhysicalReport A A))
    (root : A → BindingDigest) (role : TrialRole limbs reps) : OracleComp RawSHA (A × A) := do
  let report ← P
  let a := report.1.1.1
  match role with
  | .physical => pure (a,report.1.2.1)
  | .transfer j word => do
    let next ← simulateQ (trialPort (transferOverride (root a) j word)) P
    pure (a,next.1.1.1)
  | .field r word => do
    let seed ← RawSHA.query (b0Key (roleInput r (root a)) (roleDST r))
    let next ← simulateQ (trialPort (fieldOverride (blockKey seed.val 1 (roleDST r)) word)) P
    pure (a,next.1.1.1)

theorem deviceTrialViews_budget {A : Type} {limbs reps : Nat} (P : OracleComp RawSHA (PhysicalReport A A))
    (root : A → BindingDigest) (role : TrialRole limbs reps) (q : Nat)
    (h : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (deviceTrialViews P root role) (fun _ => True) (2*q+1) := by
  rw [show 2*q+1 = q + (1+(q+0)) by omega]
  apply isQueryBoundP_bind h
  intro report _
  cases role with
  | physical => exact isQueryBoundP_pure _ _ _
  | transfer j word =>
    exact (isQueryBoundP_bind (trialPort_budget P _ q h) (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
  | field r word =>
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) (fun _ _ =>
      isQueryBoundP_bind (trialPort_budget P _ q h) (fun _ _ => isQueryBoundP_pure _ _ 0))

def trialViewsAt {A : Type} {limbs reps : Nat} (outside : ByteArray → BindingDigest)
    (F : World limbs reps → PhysicalReport A A) (w : World limbs reps) (root : A → BindingDigest)
    (role : TrialRole limbs reps) : A × A :=
  let a := (F w).1.1.1
  match role with
  | .physical => (a,(F w).1.2.1)
  | .transfer j word => (a,(F (transferWorld w (root a) j word)).1.1.1)
  | .field r word => (a,(F (fieldWorld outside w (root a) r word)).1.1.1)

theorem deviceTrialViews_registered {A : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (P : OracleComp RawSHA (PhysicalReport A A)) (outside : ByteArray → BindingDigest)
    (F : World limbs reps → PhysicalReport A A) (law : ∀ w, run P (sha outside w) = F w)
    (w : World limbs reps) (root : A → BindingDigest) (role : TrialRole limbs reps) :
    run (deviceTrialViews P root role) (sha outside w) = trialViewsAt outside F w root role := by
  cases role with
  | physical =>
    simp only [deviceTrialViews,run,simulateQ_bind,simulateQ_pure]
    change ((run P (sha outside w)).1.1.1,(run P (sha outside w)).1.2.1) = _
    rw [law]
    rfl
  | transfer j word =>
    simp only [deviceTrialViews,run,simulateQ_bind,simulateQ_pure]
    change ((run P (sha outside w)).1.1.1,(run (simulateQ (trialPort
      (transferOverride (root (run P (sha outside w)).1.1.1) j word)) P) (sha outside w)).1.1.1) = _
    rw [law,trialPort_exact,transferOverride_exact,law]
    rfl
  | field r word =>
    simp only [deviceTrialViews,run,simulateQ_bind,simulateQ_pure,simulateQ_spec_query]
    change ((run P (sha outside w)).1.1.1,(run (simulateQ (trialPort
      (fieldOverride (firstAddress (sha outside w) (roleInput r (root (run P (sha outside w)).1.1.1))
        (roleDST r)) word)) P) (sha outside w)).1.1.1) = _
    rw [law,trialPort_exact,fieldOverride_exact fits,law]
    rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

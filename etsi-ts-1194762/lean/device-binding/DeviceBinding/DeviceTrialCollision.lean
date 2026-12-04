-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DeviceTrialRawReader

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

inductive DeviceHashSite where
  | inner
  | outer
  | fieldSeed (r : Option SMRound)

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def siteAddress (parsed : ParsedBindingTail pg v) (site : DeviceHashSite) (o : Obs) : OracleComp RawSHA ByteArray :=
  match site with
  | .inner => pure (innerMessage pg v o.output)
  | .outer => do
    let d ← RawSHA.query (innerMessage pg v o.output)
    pure (bindingAddress d (BindingTail.toBytes limbs cfg.reps (parsed.tail o.output)))
  | .fieldSeed r => pure (b0Key (roleInput r o.binding) (roleDST r))

def trialAddresses (parsed : ParsedBindingTail pg v) (P : OracleComp RawSHA (PhysicalReport Obs Obs))
    (role : TrialRole limbs cfg.reps) (site : DeviceHashSite) : OracleComp RawSHA (ByteArray × ByteArray) := do
  let pair ← deviceTrialViews P (·.binding) role
  let a ← siteAddress pg v parsed site pair.1
  let b ← siteAddress pg v parsed site pair.2
  pure (a,b)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem site_budget (parsed : ParsedBindingTail pg v) (site : DeviceHashSite) (o : Obs) :
    IsQueryBoundP (siteAddress pg v parsed site o) (fun _ => True) 1 := by
  cases site with
  | inner | fieldSeed => exact isQueryBoundP_pure _ _ _
  | outer =>
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

def checkedAddresses (select : OracleComp RawSHA (ByteArray × ByteArray)) :
    OracleComp RawSHA ((ByteArray × ByteArray) × BindingDigest × BindingDigest) := do
  let pair ← select
  let left ← RawSHA.query pair.1
  let right ← RawSHA.query pair.2
  pure (pair,left,right)

private theorem checked_public_eq (select : OracleComp RawSHA (ByteArray × ByteArray)) :
    publicBbsReader (checkedAddresses select) = compareShaCells id (publicBbsReader select) := by
  simp only [publicBbsReader,checkedAddresses,compareShaCells,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,id]

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem deviceTrial_sites_collision_le (fits : limbs*cfg.reps ≤ 65536) (parsed : ParsedBindingTail pg v)
    (P : OracleComp RawSHA (PhysicalReport Obs Obs)) (role : TrialRole limbs cfg.reps) (site : DeviceHashSite)
    (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q)
    (keys : Finset ByteArray) (covers : AllQueriesSatisfy (checkedAddresses (trialAddresses pg v parsed P role site)) (· ∈ keys)) :
    Pr{let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)}[
      let a := run (trialAddresses pg v parsed P role site) (bbsPublicFunction z)
      collideAt (bbsPublicFunction z) a.1 a.2] ≤
      (((2*q+5) * ((2*q+5)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
  let select := trialAddresses pg v parsed P role site
  have count : IsQueryBoundP select (fun _ => True) (2*q+3) :=
    isQueryBoundP_bind (n := 2*q+1) (m := 2) (deviceTrialViews_budget P _ role q budget) fun p _ =>
    isQueryBoundP_bind (site_budget pg v parsed site p.1) fun _ _ =>
    isQueryBoundP_bind (site_budget pg v parsed site p.2) fun _ _ => isQueryBoundP_pure _ _ 0
  have law := (bbsPublicExecution fits (checkedAddresses select) keys covers).prEvent_eq
    (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 = z.2.2)
  simp only [prEvent_map, checked_public_eq] at law
  have fixed (table : ByteArray → BindingDigest) : run (checkedAddresses select) table =
      let a := run select table
      (a,table a.1,table a.2) := by
    simp only [checkedAddresses,run,simulateQ_bind,simulateQ_spec_query,simulateQ_pure]
    rfl
  simp only [fixed] at law
  exact law.trans_le (comparedShaCells_collision_le id Function.injective_id _ _
    (publicBbsReader_budget select _ count))

def siteAt (table : ByteArray → BindingDigest) (parsed : ParsedBindingTail pg v) (site : DeviceHashSite)
    (o : Obs) : ByteArray :=
  match site with
  | .inner => innerMessage pg v o.output
  | .outer => outerInput pg v table parsed o.output
  | .fieldSeed r => b0Key (roleInput r o.binding) (roleDST r)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem trialAddresses_registered (fits : limbs*cfg.reps ≤ 65536) (parsed : ParsedBindingTail pg v)
    (P : OracleComp RawSHA (PhysicalReport Obs Obs)) (outside : ByteArray → BindingDigest)
    (F : World limbs cfg.reps → PhysicalReport Obs Obs) (law : ∀ w, run P (sha outside w) = F w)
    (w : World limbs cfg.reps) (role : TrialRole limbs cfg.reps) (site : DeviceHashSite) :
    run (trialAddresses pg v parsed P role site) (sha outside w) =
      let pair := trialViewsAt outside F w (·.binding) role
      (siteAt pg v (sha outside w) parsed site pair.1,siteAt pg v (sha outside w) parsed site pair.2) := by
  let table := sha outside w
  have addr (o : Obs) : run (siteAddress pg v parsed site o) table = siteAt pg v table parsed site o := by
    cases site <;> simp only [siteAddress,siteAt,outerInput,run,simulateQ_bind,simulateQ_spec_query,simulateQ_pure] <;> rfl
  simp only [trialAddresses,run,simulateQ_bind,simulateQ_pure]
  let pair := run (deviceTrialViews P (·.binding) role) table
  change (run (siteAddress pg v parsed site pair.1) table,run (siteAddress pg v parsed site pair.2) table) = _
  rw [addr,addr]
  dsimp only [pair]
  rw [deviceTrialViews_registered fits P outside F law w]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

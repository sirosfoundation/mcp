-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DeviceTrialCollision
import DeviceBinding.IssuerDomainReplay

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Compute the issuer domain from one public SHA table before choosing the
issuance and presentation continuation. -/
def issuerDomainRead (payload : ByteArray) : OracleComp RawSHA BLSScalar := do
  let b0 ← RawSHA.query (b0Key payload issuerDomainTag)
  let b1 ← RawSHA.query (blockKey b0.val 1 issuerDomainTag)
  let b2 ← RawSHA.query (blockKey (b0.val ^^^ b1.val) 2 issuerDomainTag)
  pure (bbsScalarView (toFieldWord (output b1 b2)))

theorem issuerDomainRead_budget (payload : ByteArray) :
    IsQueryBoundP (issuerDomainRead payload) (fun _ => True) 3 := by
  have one (k : ByteArray) : IsQueryBoundP (RawSHA.query k : OracleComp RawSHA BindingDigest) (fun _ => True) 1 :=
    (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  exact isQueryBoundP_bind (one _) fun _ _ => isQueryBoundP_bind (one _) fun _ _ =>
    isQueryBoundP_bind (m := 0) (one _) fun _ _ => isQueryBoundP_pure _ _ 0

theorem issuerDomainRead_fixed (payload : ByteArray) (table : ByteArray → BindingDigest) :
    run (issuerDomainRead payload) table =
      bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) := by
  rfl

/-- The setup returns an arbitrary value that selects the chronological
comparison program. The birthday argument observes the setup's raw queries
on the same cache as both confirmations. -/
theorem sampledShaCells_after_setup {S : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (setup : OracleComp RawSHA S) (select : S → OracleComp RawSHA (ByteArray × ByteArray))
    (p q : Nat) (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ s ∈ support setup, IsQueryBoundP (select s) (fun _ => True) q)
    (keys : Finset ByteArray) (covers : AllQueriesSatisfy (checkedAddresses (setup >>= select)) (· ∈ keys)) :
    Pr{let z ← $ᵗ (BbsWorldDraw limbs reps keys)}[
      let table := bbsPublicFunction z
      let pair := run (select (run setup table)) table
      collideAt table pair.1 pair.2] ≤
      (((p+q+2) * ((p+q+2)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
  let program := setup >>= select
  have count : IsQueryBoundP program (fun _ => True) (p+q) := isQueryBoundP_bind setupBudget budget
  have publicEq : publicBbsReader (checkedAddresses program) =
      compareShaCells id (publicBbsReader program) := by
    simp only [publicBbsReader,checkedAddresses,compareShaCells,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,id]
  have fixed (table : ByteArray → BindingDigest) : run (checkedAddresses program) table =
      let pair := run (select (run setup table)) table
      (pair,table pair.1,table pair.2) := by
    simp only [program,checkedAddresses,run,simulateQ_bind,simulateQ_spec_query,simulateQ_pure]
    rfl
  have law := (bbsPublicExecution fits (checkedAddresses program) keys covers).prEvent_eq
    (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 = z.2.2)
  simp only [prEvent_map, publicEq, fixed] at law
  exact law.trans_le (comparedShaCells_collision_le id Function.injective_id _ _
    (publicBbsReader_budget program _ count))

/-- A BBS replay starts only after the actual domain setup has selected its
client. Both passes use that client, and both seed confirmations use the
original cache. The three setup reads are charged once for this trial. -/
theorem sampledBbsTrial_after_domain {A : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (input : ByteArray) (client : BLSScalar → OracleComp RawSHA A) (payload : BLSScalar → A → ByteArray)
    (word : BindingDigest) (q : Nat) (budget : ∀ s, IsQueryBoundP (client s) (fun _ => True) q)
    (keys : Finset ByteArray)
    (covers : AllQueriesSatisfy (checkedAddresses (issuerDomainRead input >>= fun s =>
      (fun z => (b0Key z.1 bbsTag,b0Key z.2 bbsTag)) <$>
        bbsTrialPayloads (client s) (payload s) word)) (· ∈ keys)) :
    Pr{let z ← $ᵗ (BbsWorldDraw limbs reps keys)}[
      let table := bbsPublicFunction z
      let s := run (issuerDomainRead input) table
      let pair := run (bbsTrialPayloads (client s) (payload s) word) table
      pair.1 ≠ pair.2 ∧ table (b0Key pair.1 bbsTag) = table (b0Key pair.2 bbsTag)] ≤
      (((2*q+6) * ((2*q+6)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
  let select := fun s => (fun z : ByteArray × ByteArray => (b0Key z.1 bbsTag,b0Key z.2 bbsTag)) <$>
    bbsTrialPayloads (client s) (payload s) word
  have h := sampledShaCells_after_setup fits (issuerDomainRead input) select 3 (2*q+1)
    (issuerDomainRead_budget input) (fun s _ => (isQueryBoundP_map_iff _ _ _).mpr
      (bbsTrialPayloads_budget (client s) (payload s) word q (budget s))) keys covers
  rw [show 3 + (2*q+1) + 2 = 2*q+6 by omega] at h
  have law (s : BLSScalar) (table : ByteArray → BindingDigest) : run (select s) table =
      let pair := run (bbsTrialPayloads (client s) (payload s) word) table
      (b0Key pair.1 bbsTag,b0Key pair.2 bbsTag) := by
    simp only [select,run,simulateQ_map]
    rfl
  refine (prEvent_mono _ _ _ (fun z hz => ?_)).trans h
  let t := bbsPublicFunction z
  change collideAt t (run (select (run (issuerDomainRead input) t)) t).1
    (run (select (run (issuerDomainRead input) t)) t).2
  rw [law]
  exact ⟨fun eq => hz.1 (b0Key_injective bbsTag eq),hz.2⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

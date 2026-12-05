-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SelectedDevicePublicCollision
import DeviceBinding.IssuerDomainReplay

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Compute the issuer domain from one public SHA table before choosing the
issuance and presentation continuation. -/
def issuerDomainRead (payload : ByteArray) : OracleComp RawSHA Nat := do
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

theorem issuerDomainRead_raw (payload : ByteArray) :
    publicBbsReader (issuerDomainRead payload) = bbsScalarView <$> nativeExpand payload issuerDomainTag := by
  simp only [publicBbsReader,issuerDomainRead,nativeExpand,expand,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    map_bind,map_pure]

theorem issuerDomainRead_replay {limbs reps : Nat} (fits : limbs*reps ≤ 65536) (payload : ByteArray)
    (outside : ByteArray → BindingDigest) (s : SeedTable) (w : World limbs reps) :
    run (issuerDomainRead payload) (sha (bbsOutside outside s) w) =
      bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag)) := by
  rw [issuerDomainRead_fixed,issuerDomain_replay fits]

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

/-- Conditional collision law for an adaptive setup and selected confirmation
on the same SHA oracle, with one pre-registered cell already present. The
setup and comparison may ask for that cell as ordinary raw SHA queries. -/
theorem sampledShaCells_after_setup_one {S : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (setup : OracleComp RawSHA S) (select : S → OracleComp RawSHA (ByteArray × ByteArray))
    (p q : Nat) (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ s ∈ support setup, IsQueryBoundP (select s) (fun _ => True) q)
    (keys : Finset ByteArray) (covers : AllQueriesSatisfy (checkedAddresses (setup >>= select)) (· ∈ keys))
    (seed : ByteArray) (digest : BindingDigest) :
    Pr{let z ← $ᵗ (BbsWorldDraw limbs reps keys)}[
      let table := Function.update (bbsPublicFunction z) seed digest
      let pair := run (select (run setup table)) table
      collideAt table pair.1 pair.2] ≤
      (((p+q+2) * (p+q+3) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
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
  let initial : Cache := Function.update (fun _ => none) seed (some digest)
  have overlay (table : ByteArray → BindingDigest) :
      (fun k => (initial k).getD (table k)) = Function.update table seed digest := by
    funext k
    by_cases same : k = seed
    · subst k
      simp [initial]
    · simp [initial, same]
  have law := (bbsPublicExecution_from fits (checkedAddresses program) keys covers initial).prEvent_eq
    (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 = z.2.2)
  simp only [prEvent_map, overlay, publicEq, fixed] at law
  exact law.trans_le (comparedShaCells_collision_le_from_one id Function.injective_id _ _
    (publicBbsReader_budget program _ count) seed digest)

/-- A BBS replay starts only after the actual domain setup has selected its
client. Both passes use that client, and both seed confirmations use the
original cache. The three setup reads are charged once for this trial. -/
theorem sampledBbsTrial_after_domain {A : Type} {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (input : ByteArray) (client : Nat → OracleComp RawSHA A) (payload : Nat → A → ByteArray)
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
  have law (s : Nat) (table : ByteArray → BindingDigest) : run (select s) table =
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

/-- A finite family of post-setup trials shares a footprint and original
cache. The query loss is for one trial before applying the union bound. -/
theorem sampledShaTrials_after_setup {S R : Type} [Fintype R] {limbs reps : Nat}
    (fits : limbs*reps ≤ 65536) (setup : OracleComp RawSHA S)
    (select : R → S → OracleComp RawSHA (ByteArray × ByteArray))
    (p q : Nat) (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ i s, IsQueryBoundP (select i s) (fun _ => True) q) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      Pr{let z ← $ᵗ (BbsWorldDraw limbs reps keys)}[
        ∃ i, let table := bbsPublicFunction z
             let pair := run (select i (run setup table)) table
             collideAt table pair.1 pair.2] ≤
      (Fintype.card R : ℝ≥0∞) *
        ((((p+q+2) * ((p+q+2)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  let trials := fun i => checkedAddresses (setup >>= select i)
  refine ⟨Finset.univ.biUnion (fun i => possibleQueryKeys (trials i)),fun keys incl => ?_⟩
  let bad (i : R) (z : BbsWorldDraw limbs reps keys) :=
    let table := bbsPublicFunction z
    let pair := run (select i (run setup table)) table
    collideAt table pair.1 pair.2
  apply prEvent_exists_le_card_mul ($ᵗ (BbsWorldDraw limbs reps keys)) bad
  intro i
  apply sampledShaCells_after_setup fits setup (select i) p q setupBudget (fun s _ => budget i s)
  apply (allQueriesSatisfy_possibleQueryKeys (trials i)).mono
  intro k hk
  exact incl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩)

/-- A finite family of post-setup trials shares a footprint and original
cache. The query loss is for one trial before applying the union bound. -/
theorem sampledShaTrials_after_setup_from_one {S R : Type} [Fintype R] {limbs reps : Nat}
    (fits : limbs*reps ≤ 65536) (setup : OracleComp RawSHA S)
    (select : R → S → OracleComp RawSHA (ByteArray × ByteArray))
    (p q : Nat) (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ i s, IsQueryBoundP (select i s) (fun _ => True) q)
    (seed : ByteArray) (digest : BindingDigest) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      Pr{let z ← $ᵗ (BbsWorldDraw limbs reps keys)}[
        ∃ i, let table := Function.update (bbsPublicFunction z) seed digest
             let pair := run (select i (run setup table)) table
             collideAt table pair.1 pair.2] ≤
      (Fintype.card R : ℝ≥0∞) *
        ((((p+q+2) * (p+q+3) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  let trials := fun i => checkedAddresses (setup >>= select i)
  refine ⟨Finset.univ.biUnion (fun i => possibleQueryKeys (trials i)),fun keys incl => ?_⟩
  let bad (i : R) (z : BbsWorldDraw limbs reps keys) :=
    let table := Function.update (bbsPublicFunction z) seed digest
    let pair := run (select i (run setup table)) table
    collideAt table pair.1 pair.2
  apply prEvent_exists_le_card_mul ($ᵗ (BbsWorldDraw limbs reps keys)) bad
  intro i
  refine sampledShaCells_after_setup_one fits setup (select i) p q setupBudget (fun s _ => budget i s)
    keys ?_ seed digest
  apply (allQueriesSatisfy_possibleQueryKeys (trials i)).mono
  intro k hk
  exact incl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩)

section Selected

variable {S G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {issuers : S → Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : ∀ s, PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers s) pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The selected BBS collision is covered even when the verifier, payload
and entire deterministic replay client are chosen by the actual setup.
The setup runs before either pass and the same result is retained in both. -/
theorem selectedBbsCollision_after_setup (fits : limbs*cfg.reps ≤ 65536)
    (setup : OracleComp RawSHA S) (client : S → OracleComp RawSHA (PhysicalReport Obs Obs))
    (p q : Nat) (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ s, IsQueryBoundP (client s) (fun _ => True) q) {V : Nat} (ys : Fin V → BindingDigest) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      ∀ score : S → Obs × SigningLog → Bool,
        Pr{let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)}[
          let s := run setup (bbsPublicFunction z)
          let outside := bbsOutsideBytes z.2
          BbsB0Collision pg (v s) outside (score s)
            (fun ws => run (client s) (sha (bbsOutside outside ws.2) ws.1)) z.1.1 z.1.2 ys] ≤
        V * ((((p+2*q+3) * ((p+2*q+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  let payload (s : S) (r : PhysicalReport Obs Obs) := bbsPayload pg (v s) r.1.1.1.output
  let select (i : Fin V) (s : S) := (fun z : ByteArray × ByteArray =>
    (b0Key z.1 bbsTag,b0Key z.2 bbsTag)) <$> bbsTrialPayloads (client s) (payload s) (ys i)
  have count (i : Fin V) (s : S) : IsQueryBoundP (select i s) (fun _ => True) (2*q+1) :=
    (isQueryBoundP_map_iff _ _ _).mpr (bbsTrialPayloads_budget _ _ _ q (budget s))
  obtain ⟨footprint,bound⟩ := sampledShaTrials_after_setup fits setup select p (2*q+1) setupBudget count
  refine ⟨footprint,fun keys incl score => ?_⟩
  have h := bound keys incl
  rw [Fintype.card_fin,show p + (2*q+1) + 2 = p+2*q+3 by omega] at h
  refine (prEvent_mono _ _ _ (fun z hit => ?_)).trans h
  let table := bbsPublicFunction z
  let s := run setup table
  let outside := bbsOutsideBytes z.2
  obtain ⟨i,found⟩ := selectedBbsCollision_in_trials pg (v s) fits outside (score s) _ (client s)
    (fun _ _ => rfl) z.1.1 z.1.2 ys hit
  refine ⟨i, ?_⟩
  let pair := run (bbsTrialPayloads (client s) (payload s) (ys i)) table
  have law : run (select i s) table = (b0Key pair.1 bbsTag,b0Key pair.2 bbsTag) := by
    simp only [select,pair,run,simulateQ_map]
    rfl
  change collideAt table (run (select i s) table).1 (run (select i s) table).2
  rw [law]
  exact ⟨fun eq => found.1 (b0Key_injective bbsTag eq),found.2⟩

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The selected BBS collision is covered even when the verifier, payload
and entire deterministic replay client are chosen by the actual setup.
The setup runs before either pass and the same result is retained in both. -/
theorem selectedBbsCollision_after_setup_from_one (fits : limbs*cfg.reps ≤ 65536)
    (setup : OracleComp RawSHA S) (client : S → OracleComp RawSHA (PhysicalReport Obs Obs))
    (p q : Nat) (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ s, IsQueryBoundP (client s) (fun _ => True) q) {V : Nat} (ys : Fin V → BindingDigest)
    (seed : ByteArray) (digest : BindingDigest)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      ∀ score : S → Obs × SigningLog → Bool,
        Pr{let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)}[
          let s := run setup (Function.update (bbsPublicFunction z) seed digest)
          let outside := Function.update (bbsOutsideBytes z.2) seed digest
          BbsB0Collision pg (v s) outside (score s)
            (fun ws => run (client s) (sha (bbsOutside outside ws.2) ws.1)) z.1.1 z.1.2 ys] ≤
        V * ((((p+2*q+3) * (p+2*q+4) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  let payload (s : S) (r : PhysicalReport Obs Obs) := bbsPayload pg (v s) r.1.1.1.output
  let select (i : Fin V) (s : S) := (fun z : ByteArray × ByteArray =>
    (b0Key z.1 bbsTag,b0Key z.2 bbsTag)) <$> bbsTrialPayloads (client s) (payload s) (ys i)
  have count (i : Fin V) (s : S) : IsQueryBoundP (select i s) (fun _ => True) (2*q+1) :=
    (isQueryBoundP_map_iff _ _ _).mpr (bbsTrialPayloads_budget _ _ _ q (budget s))
  obtain ⟨footprint,bound⟩ := sampledShaTrials_after_setup_from_one fits setup select p (2*q+1) setupBudget count seed digest
  refine ⟨footprint,fun keys incl score => ?_⟩
  have h := bound keys incl
  rw [Fintype.card_fin,show p + (2*q+1) + 2 = p+2*q+3 by omega,
    show p + (2*q+1) + 3 = p+2*q+4 by omega] at h
  refine (prEvent_mono _ _ _ (fun z hit => ?_)).trans h
  let table := Function.update (bbsPublicFunction z) seed digest
  let s := run setup table
  let outside := Function.update (bbsOutsideBytes z.2) seed digest
  have actual : sha (bbsOutside outside z.1.2) z.1.1 = table :=
    schemaCell_replayOutside fits _ _ _ seed digest outsideBbs outsideDevice
  obtain ⟨i,found⟩ := selectedBbsCollision_in_trials pg (v s) fits outside (score s) _ (client s)
    (fun _ _ => rfl) z.1.1 z.1.2 ys hit
  refine ⟨i, ?_⟩
  let pair := run (bbsTrialPayloads (client s) (payload s) (ys i)) table
  have law : run (select i s) table = (b0Key pair.1 bbsTag,b0Key pair.2 bbsTag) := by
    simp only [select,pair,run,simulateQ_map]
    rfl
  change collideAt table (run (select i s) table).1 (run (select i s) table).2
  rw [actual] at found
  rw [law]
  exact ⟨fun eq => found.1 (b0Key_injective bbsTag eq),found.2⟩

omit [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem deviceSite_budget (s : S) (parsed : ParsedBindingTail pg (v s)) (site : DeviceHashSite) (o : Obs) :
    IsQueryBoundP (siteAddress pg (v s) parsed site o) (fun _ => True) 1 := by
  cases site with
  | inner | fieldSeed => exact isQueryBoundP_pure _ _ _
  | outer =>
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The actual selected device collision uses the same adaptive setup in the
physical, transfer, link and point-addition trials. The selected trial is
covered by the finite union over all candidates, including the fallback. -/
theorem selectedDeviceCollision_after_setup {R : Type} [Fintype R] {bits T U : Nat}
    (fits : bits ≤ 256) (indexFits : limbs*cfg.reps ≤ 65536)
    (setup : OracleComp RawSHA S) (parsed : ∀ s, ParsedBindingTail pg (v s))
    (rounds : R → SMRound) (x : Sample) (xs : SearchCoins cfg.reps T U)
    (client : S → OracleComp RawSHA (PhysicalReport Obs Obs)) (p q : Nat)
    (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ s, IsQueryBoundP (client s) (fun _ => True) q) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      ∀ score : S → Obs × SigningLog → Bool,
        Pr{let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)}[
          let s := run setup (bbsPublicFunction z)
          let outside := bbsOutsideBytes z.2
          deviceSelectedBad pg (v s) fits (parsed s) rounds (score s) outside z.1.2 z.1.1
            (fun ws => run (client s) (sha (bbsOutside outside ws.2) ws.1)) x xs] ≤
        ((2 + limbs*(T+1)*2 + (Fintype.card R+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
          ((((p+2*q+5) * ((p+2*q+5)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  let select (i : DeviceTrialIndex limbs T U R) (s : S) :=
    let (role,site) := indexedDeviceTrial rounds xs i
    trialAddresses pg (v s) (parsed s) (client s) role site
  have count (i : DeviceTrialIndex limbs T U R) (s : S) : IsQueryBoundP (select i s) (fun _ => True) (2*q+3) := by
    rcases h : indexedDeviceTrial rounds xs i with ⟨role,site⟩
    simp only [select,h,trialAddresses]
    exact isQueryBoundP_bind (n := 2*q+1) (m := 2) (deviceTrialViews_budget _ _ role q (budget s)) fun pair _ =>
      isQueryBoundP_bind (deviceSite_budget pg v s (parsed s) site pair.1) fun _ _ =>
      isQueryBoundP_bind (deviceSite_budget pg v s (parsed s) site pair.2) fun _ _ => isQueryBoundP_pure _ _ 0
  obtain ⟨footprint,bound⟩ := sampledShaTrials_after_setup indexFits setup select p (2*q+3) setupBudget count
  refine ⟨footprint,fun keys incl score => ?_⟩
  have h := bound keys incl
  rw [deviceTrialIndex_card,show p + (2*q+3) + 2 = p+2*q+5 by omega] at h
  refine (prEvent_mono _ _ _ (fun z hit => ?_)).trans h
  let table := bbsPublicFunction z
  let s := run setup table
  let base := bbsOutside (bbsOutsideBytes z.2) z.1.2
  let F := fun w : World limbs cfg.reps => run (client s) (sha base w)
  let record : SearchRecord Obs limbs cfg.reps T U := (x,((F,z.1.1),xs))
  obtain ⟨i,found⟩ := selectedCollision_in_trials pg (v s) fits base (parsed s) rounds (score s) record hit
  refine ⟨i,?_⟩
  change collideAt (sha base z.1.1)
    (run (trialAddresses pg (v s) (parsed s) (client s) _ _) (sha base z.1.1)).1
    (run (trialAddresses pg (v s) (parsed s) (client s) _ _) (sha base z.1.1)).2
  rw [trialAddresses_registered pg (v s) indexFits (parsed s) (client s) base F (fun _ => rfl)]
  exact found

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The actual selected device collision uses the same adaptive setup in the
physical, transfer, link and point-addition trials. The selected trial is
covered by the finite union over all candidates, including the fallback. -/
theorem selectedDeviceCollision_after_setup_from_one {R : Type} [Fintype R] {bits T U : Nat}
    (fits : bits ≤ 256) (indexFits : limbs*cfg.reps ≤ 65536)
    (setup : OracleComp RawSHA S) (parsed : ∀ s, ParsedBindingTail pg (v s))
    (rounds : R → SMRound) (x : Sample) (xs : SearchCoins cfg.reps T U)
    (client : S → OracleComp RawSHA (PhysicalReport Obs Obs)) (p q : Nat)
    (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ s, IsQueryBoundP (client s) (fun _ => True) q)
    (seed : ByteArray) (digest : BindingDigest)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      ∀ score : S → Obs × SigningLog → Bool,
        Pr{let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)}[
          let s := run setup (Function.update (bbsPublicFunction z) seed digest)
          let outside := Function.update (bbsOutsideBytes z.2) seed digest
          deviceSelectedBad pg (v s) fits (parsed s) rounds (score s) outside z.1.2 z.1.1
            (fun ws => run (client s) (sha (bbsOutside outside ws.2) ws.1)) x xs] ≤
        ((2 + limbs*(T+1)*2 + (Fintype.card R+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
          ((((p+2*q+5) * (p+2*q+6) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  let select (i : DeviceTrialIndex limbs T U R) (s : S) :=
    let (role,site) := indexedDeviceTrial rounds xs i
    trialAddresses pg (v s) (parsed s) (client s) role site
  have count (i : DeviceTrialIndex limbs T U R) (s : S) : IsQueryBoundP (select i s) (fun _ => True) (2*q+3) := by
    rcases h : indexedDeviceTrial rounds xs i with ⟨role,site⟩
    simp only [select,h,trialAddresses]
    exact isQueryBoundP_bind (n := 2*q+1) (m := 2) (deviceTrialViews_budget _ _ role q (budget s)) fun pair _ =>
      isQueryBoundP_bind (deviceSite_budget pg v s (parsed s) site pair.1) fun _ _ =>
      isQueryBoundP_bind (deviceSite_budget pg v s (parsed s) site pair.2) fun _ _ => isQueryBoundP_pure _ _ 0
  obtain ⟨footprint,bound⟩ := sampledShaTrials_after_setup_from_one indexFits setup select p (2*q+3) setupBudget count seed digest
  refine ⟨footprint,fun keys incl score => ?_⟩
  have h := bound keys incl
  rw [deviceTrialIndex_card,show p + (2*q+3) + 2 = p+2*q+5 by omega,
    show p + (2*q+3) + 3 = p+2*q+6 by omega] at h
  refine (prEvent_mono _ _ _ (fun z hit => ?_)).trans h
  let table := Function.update (bbsPublicFunction z) seed digest
  let s := run setup table
  let base := bbsOutside (Function.update (bbsOutsideBytes z.2) seed digest) z.1.2
  let F := fun w : World limbs cfg.reps => run (client s) (sha base w)
  let record : SearchRecord Obs limbs cfg.reps T U := (x,((F,z.1.1),xs))
  obtain ⟨i,found⟩ := selectedCollision_in_trials pg (v s) fits base (parsed s) rounds (score s) record hit
  refine ⟨i,?_⟩
  have actual : sha base z.1.1 = table :=
    schemaCell_replayOutside indexFits _ _ _ seed digest outsideBbs outsideDevice
  change collideAt table (run (select i s) table).1 (run (select i s) table).2
  rw [← actual]
  change collideAt (sha base z.1.1)
    (run (trialAddresses pg (v s) (parsed s) (client s) _ _) (sha base z.1.1)).1
    (run (trialAddresses pg (v s) (parsed s) (client s) _ _) (sha base z.1.1)).2
  rw [trialAddresses_registered pg (v s) indexFits (parsed s) (client s) base F (fun _ => rfl)]
  exact found

end Selected

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

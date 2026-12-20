-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DomainSetupBudget

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials Rewinding
open CanonicalFourSlot Socket ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- A deterministic setup reader has only finitely many possible outputs,
even if its result type, such as a natural-number domain, is infinite. -/
theorem finiteSetupOutput {S : Type} (setup : OracleComp RawSHA S) :
    (Set.range fun table : ByteArray → BindingDigest => run setup table).Finite := by
  induction setup using OracleComp.inductionOn with
  | pure s =>
    change (Set.range fun _ : ByteArray → BindingDigest => s).Finite
    rw [Set.range_const]
    exact Set.finite_singleton s
  | query_bind key next ih =>
    apply (Set.finite_iUnion ih).subset
    rintro _ ⟨table,rfl⟩
    exact Set.mem_iUnion.mpr ⟨table key,table,rfl⟩

private theorem privateTape_marginal {S A : Type} [Finite S] (draw : S → ProbComp A) (s : S) :
    (fun tape => tape s) <$> fixedTape.eagerTable draw =ᵈ draw s := by
  refine (ResetPolicy.eagerTable_marginal fixedTape draw s).trans ?_
  change (do (simulateQ (coins (S := Unit)) (draw s)).run' (← pure ())) =ᵈ _
  rw [StateT.run'_eq, Star.coins_run_any, Functor.map_map]
  simp

/-- Only the private randomness is sampled before the public table. The
setup outcome still depends on the table and selects which private state
and replay client to use. Each selected result has its ordinary private law. -/
theorem presampleSetupPrivateDraw {S A : Type} [Finite S] (draw : S → ProbComp A) :
    ∃ privateTape : ProbComp (S → A),
      (∀ tape ∈ support privateTape, ∀ s, tape s ∈ support (draw s)) ∧
      ∀ {E B : Type} (world : ProbComp E) (setup : E → S) (finish : E → A → ProbComp B),
        (world >>= fun e => draw (setup e) >>= finish e) =ᵈ
          (privateTape >>= fun tape => world >>= fun e => finish e (tape (setup e))) := by
  let tapeDraw := fixedTape.eagerTable draw
  refine ⟨tapeDraw,?_,?_⟩
  · intro tape ht s
    by_contra off
    have zero := (prEvent_eq_zero_iff (draw s) (· = tape s)).mpr (fun a ha h => off (h ▸ ha))
    have law := (privateTape_marginal draw s).prEvent_eq (· = tape s)
    have absent := (prEvent_eq_zero_iff _ _).mp (law.trans zero)
    have present : tape s ∈ support ((fun t : S → A => t s) <$> tapeDraw) := by
      rw [support_map]
      exact ⟨tape,ht,rfl⟩
    exact absent (tape s) present rfl
  · intro E B world setup finish
    refine _root_.EvalDistEq.trans (_root_.EvalDistEq.bind_right world fun e => ?_)
      (OracleComp.EvalDistEq.bind_bind_swap world tapeDraw (fun e tape => finish e (tape (setup e))))
    simpa only [tapeDraw,bind_map_left] using ((privateTape_marginal draw (setup e)).symm.bind_left (finish e))

variable {S A G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {issuers : S → Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : ∀ s, A → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers s) pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

open Classical in
omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Average both actual selected collision events over private choices made
after adaptive public setup. The private choice can include the pre-nonce
wallet state and a budgeted deterministic client for signed replays. The
birthday argument runs the setup and selected trial on a common cache. -/
theorem selectedCollisions_after_setup {R : Type} [Fintype R] {bits T U V : Nat}
    (fits : bits ≤ 256) (indexFits : limbs*cfg.reps ≤ 65536)
    (setup : OracleComp RawSHA S) (draw : S → ProbComp A)
    (parsed : ∀ s a, ParsedBindingTail pg (v s a)) (score : S → A → Obs × SigningLog → Bool)
    (rounds : R → SMRound) (x : Sample) (xs : SearchCoins cfg.reps T U) (ys : Fin V → BindingDigest)
    (client : A → OracleComp RawSHA (PhysicalReport Obs Obs)) (p q : Nat)
    (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ s a, a ∈ support (draw s) → IsQueryBoundP (client a) (fun _ => True) q) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      Pr{let b ← (do
        let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)
        let s := run setup (bbsPublicFunction z)
        let a ← draw s
        let outside := bbsOutsideBytes z.2
        let family := fun ws : World limbs cfg.reps × SeedTable => run (client a) (sha (bbsOutside outside ws.2) ws.1)
        pure (decide (deviceSelectedBad pg (v s a) fits (parsed s a) rounds (score s a)
            outside z.1.2 z.1.1 family x xs ∨
          BbsB0Collision pg (v s a) outside (score s a) family z.1.1 z.1.2 ys)))}[b = true] ≤
        ((2 + limbs*(T+1)*2 + (Fintype.card R+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
          ((((p+2*q+5) * ((p+2*q+5)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
        V * ((((p+2*q+3) * ((p+2*q+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  let possible := Set.range fun table : ByteArray → BindingDigest => run setup table
  let Setup := ↥possible
  let setupFinite : Fintype Setup := (finiteSetupOutput setup).fintype
  let read (table : ByteArray → BindingDigest) : Setup := ⟨run setup table,table,rfl⟩
  obtain ⟨tapes,supported,law⟩ := presampleSetupPrivateDraw (fun s : Setup => draw s.val)
  let choice (tape : Setup → A) (s : S) : A := if h : s ∈ possible then tape ⟨s,h⟩ else tape (read (fun _ => 0))
  have spent (tape : Setup → A) (ht : tape ∈ support tapes) (s : S) :
      IsQueryBoundP (client (choice tape s)) (fun _ => True) q := by
    unfold choice
    split
    · rename_i h
      exact budget s _ (supported tape ht ⟨s,h⟩)
    · exact budget (read (fun _ => 0)).val _ (supported tape ht (read (fun _ => 0)))
  let Tape := ↥(support tapes)
  let tapeFinite : Fintype Tape := (finite_private_support tapes).fintype
  choose deviceKeys deviceBound using fun tape : Tape =>
    selectedDeviceCollision_after_setup pg (fun s => v s (choice tape.val s)) fits indexFits setup
      (fun s => parsed s (choice tape.val s)) rounds x xs (fun s => client (choice tape.val s)) p q
      setupBudget (spent tape.val tape.property)
  choose bbsKeys bbsBound using fun tape : Tape =>
    selectedBbsCollision_after_setup pg (fun s => v s (choice tape.val s)) indexFits setup
      (fun s => client (choice tape.val s)) p q setupBudget (spent tape.val tape.property) ys
  refine ⟨Finset.univ.biUnion (fun tape => deviceKeys tape ∪ bbsKeys tape),fun keys incl => ?_⟩
  let finish (z : BbsWorldDraw limbs cfg.reps keys) (a : A) : ProbComp Bool := do
    let s := run setup (bbsPublicFunction z)
    let outside := bbsOutsideBytes z.2
    let family := fun ws : World limbs cfg.reps × SeedTable => run (client a) (sha (bbsOutside outside ws.2) ws.1)
    pure (decide (deviceSelectedBad pg (v s a) fits (parsed s a) rounds (score s a)
        outside z.1.2 z.1.1 family x xs ∨
      BbsB0Collision pg (v s a) outside (score s a) family z.1.1 z.1.2 ys))
  change Pr{let b ← (($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>= fun z =>
    draw (read (bbsPublicFunction z)).val >>= finish z)}[b = true] ≤ _
  rw [(law _ (fun z => read (bbsPublicFunction z)) finish).prEvent_eq]
  apply prEvent_bind_le_of_forall_le_of_support
  intro tape ht
  let t : Tape := ⟨tape,ht⟩
  have sub : deviceKeys t ∪ bbsKeys t ⊆ keys := by
    intro k hk
    exact incl (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hk⟩)
  have device := deviceBound t keys (Finset.subset_union_left.trans sub) (fun s => score s (choice tape s))
  have bbs := bbsBound t keys (Finset.subset_union_right.trans sub) (fun s => score s (choice tape s))
  have chosen (table : ByteArray → BindingDigest) : choice tape (run setup table) = tape (read table) := by
    have mem : run setup table ∈ possible := ⟨table,rfl⟩
    simp only [choice,mem,dite_true,read]
  let world := ($ᵗ (BbsWorldDraw limbs cfg.reps keys))
  let dBad (z : BbsWorldDraw limbs cfg.reps keys) :=
    let s := run setup (bbsPublicFunction z)
    let a := choice tape s
    let outside := bbsOutsideBytes z.2
    deviceSelectedBad pg (v s a) fits (parsed s a) rounds (score s a) outside z.1.2 z.1.1
      (fun ws => run (client a) (sha (bbsOutside outside ws.2) ws.1)) x xs
  let bBad (z : BbsWorldDraw limbs cfg.reps keys) :=
    let s := run setup (bbsPublicFunction z)
    let a := choice tape s
    let outside := bbsOutsideBytes z.2
    BbsB0Collision pg (v s a) outside (score s a)
      (fun ws => run (client a) (sha (bbsOutside outside ws.2) ws.1)) z.1.1 z.1.2 ys
  have project : (world >>= fun z => finish z (tape (read (bbsPublicFunction z)))) =
      (fun z => decide (dBad z ∨ bBad z)) <$> world := by
    simp only [finish,← chosen,dBad,bBad,map_eq_bind_pure_comp,Function.comp_def]
  rw [project,prEvent_map]
  simp only [decide_eq_true_eq]
  exact (prEvent_or_le world dBad bBad).trans (add_le_add device bbs)

open Classical in
omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Selected device and BBS collision trials after adaptive setup and private
issuance preserve a single registered exterior SHA cell. -/
theorem selectedCollisions_after_setup_from_one {R : Type} [Fintype R] {bits T U V : Nat}
    (fits : bits ≤ 256) (indexFits : limbs*cfg.reps ≤ 65536)
    (setup : OracleComp RawSHA S) (draw : S → ProbComp A)
    (parsed : ∀ s a, ParsedBindingTail pg (v s a)) (score : S → A → Obs × SigningLog → Bool)
    (rounds : R → SMRound) (x : Sample) (xs : SearchCoins cfg.reps T U) (ys : Fin V → BindingDigest)
    (client : A → OracleComp RawSHA (PhysicalReport Obs Obs)) (p q : Nat)
    (setupBudget : IsQueryBoundP setup (fun _ => True) p)
    (budget : ∀ s a, a ∈ support (draw s) → IsQueryBoundP (client a) (fun _ => True) q)
    (seed : ByteArray) (digest : BindingDigest)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      Pr{let b ← (do
        let z ← $ᵗ (BbsWorldDraw limbs cfg.reps keys)
        let s := run setup (Function.update (bbsPublicFunction z) seed digest)
        let a ← draw s
        let outside := Function.update (bbsOutsideBytes z.2) seed digest
        let family := fun ws : World limbs cfg.reps × SeedTable => run (client a) (sha (bbsOutside outside ws.2) ws.1)
        pure (decide (deviceSelectedBad pg (v s a) fits (parsed s a) rounds (score s a)
            outside z.1.2 z.1.1 family x xs ∨
          BbsB0Collision pg (v s a) outside (score s a) family z.1.1 z.1.2 ys)))}[b = true] ≤
        ((2 + limbs*(T+1)*2 + (Fintype.card R+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
          ((((p+2*q+5) * (p+2*q+6) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
        V * ((((p+2*q+3) * (p+2*q+4) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) := by
  classical
  let possible := Set.range fun table : ByteArray → BindingDigest => run setup table
  let Setup := ↥possible
  let setupFinite : Fintype Setup := (finiteSetupOutput setup).fintype
  let read (table : ByteArray → BindingDigest) : Setup := ⟨run setup table,table,rfl⟩
  obtain ⟨tapes,supported,law⟩ := presampleSetupPrivateDraw (fun s : Setup => draw s.val)
  let choice (tape : Setup → A) (s : S) : A := if h : s ∈ possible then tape ⟨s,h⟩ else tape (read (fun _ => 0))
  have spent (tape : Setup → A) (ht : tape ∈ support tapes) (s : S) :
      IsQueryBoundP (client (choice tape s)) (fun _ => True) q := by
    unfold choice
    split
    · rename_i h
      exact budget s _ (supported tape ht ⟨s,h⟩)
    · exact budget (read (fun _ => 0)).val _ (supported tape ht (read (fun _ => 0)))
  let Tape := ↥(support tapes)
  let tapeFinite : Fintype Tape := (finite_private_support tapes).fintype
  choose deviceKeys deviceBound using fun tape : Tape =>
    selectedDeviceCollision_after_setup_from_one pg (fun s => v s (choice tape.val s)) fits indexFits setup
      (fun s => parsed s (choice tape.val s)) rounds x xs (fun s => client (choice tape.val s)) p q
      setupBudget (spent tape.val tape.property) seed digest outsideBbs outsideDevice
  choose bbsKeys bbsBound using fun tape : Tape =>
    selectedBbsCollision_after_setup_from_one pg (fun s => v s (choice tape.val s)) indexFits setup
      (fun s => client (choice tape.val s)) p q setupBudget (spent tape.val tape.property) ys
      seed digest outsideBbs outsideDevice
  refine ⟨Finset.univ.biUnion (fun tape => deviceKeys tape ∪ bbsKeys tape),fun keys incl => ?_⟩
  let finish (z : BbsWorldDraw limbs cfg.reps keys) (a : A) : ProbComp Bool := do
    let s := run setup (Function.update (bbsPublicFunction z) seed digest)
    let outside := Function.update (bbsOutsideBytes z.2) seed digest
    let family := fun ws : World limbs cfg.reps × SeedTable => run (client a) (sha (bbsOutside outside ws.2) ws.1)
    pure (decide (deviceSelectedBad pg (v s a) fits (parsed s a) rounds (score s a)
        outside z.1.2 z.1.1 family x xs ∨
      BbsB0Collision pg (v s a) outside (score s a) family z.1.1 z.1.2 ys))
  change Pr{let b ← (($ᵗ (BbsWorldDraw limbs cfg.reps keys)) >>= fun z =>
    draw (read (Function.update (bbsPublicFunction z) seed digest)).val >>= finish z)}[b = true] ≤ _
  rw [(law _ (fun z => read (Function.update (bbsPublicFunction z) seed digest)) finish).prEvent_eq]
  apply prEvent_bind_le_of_forall_le_of_support
  intro tape ht
  let t : Tape := ⟨tape,ht⟩
  have sub : deviceKeys t ∪ bbsKeys t ⊆ keys := by
    intro k hk
    exact incl (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hk⟩)
  have device := deviceBound t keys (Finset.subset_union_left.trans sub) (fun s => score s (choice tape s))
  have bbs := bbsBound t keys (Finset.subset_union_right.trans sub) (fun s => score s (choice tape s))
  have chosen (table : ByteArray → BindingDigest) : choice tape (run setup table) = tape (read table) := by
    have mem : run setup table ∈ possible := ⟨table,rfl⟩
    simp only [choice,mem,dite_true,read]
  let world := ($ᵗ (BbsWorldDraw limbs cfg.reps keys))
  let dBad (z : BbsWorldDraw limbs cfg.reps keys) :=
    let s := run setup (Function.update (bbsPublicFunction z) seed digest)
    let a := choice tape s
    let outside := Function.update (bbsOutsideBytes z.2) seed digest
    deviceSelectedBad pg (v s a) fits (parsed s a) rounds (score s a) outside z.1.2 z.1.1
      (fun ws => run (client a) (sha (bbsOutside outside ws.2) ws.1)) x xs
  let bBad (z : BbsWorldDraw limbs cfg.reps keys) :=
    let s := run setup (Function.update (bbsPublicFunction z) seed digest)
    let a := choice tape s
    let outside := Function.update (bbsOutsideBytes z.2) seed digest
    BbsB0Collision pg (v s a) outside (score s a)
      (fun ws => run (client a) (sha (bbsOutside outside ws.2) ws.1)) z.1.1 z.1.2 ys
  have project : (world >>= fun z => finish z (tape (read (Function.update (bbsPublicFunction z) seed digest)))) =
      (fun z => decide (dBad z ∨ bBad z)) <$> world := by
    simp only [finish,← chosen,dBad,bBad,map_eq_bind_pure_comp,Function.comp_def]
  rw [project,prEvent_map]
  simp only [decide_eq_true_eq]
  exact (prEvent_or_le world dBad bBad).trans (add_le_add device bbs)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

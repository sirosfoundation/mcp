-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicScalarReplay

/-! # Availability of scalar replays on the public hash table

Each role is analysed on one slice of the same raw table. Fix the outside
cells and vary the first output blocks indexed by their b0 digests. The
raw program can address any byte string, including intermediate blocks.
The counting argument is the BBS seed argument applied to all three DSTs.
-/
namespace DeviceBinding.SharedShaReplay.FourEntry

open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryCommon

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

private theorem route_exact {A : Type} (P : OracleComp RawSHA A)
    (outside : ByteArray → BindingDigest) (dst : ByteArray) (words : SeedTable) :
    run (simulateQ (routeFirst outside dst) P) words = run P (joinFirst outside dst words) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind key next ih =>
    simp only [run, simulateQ_bind, simulateQ_spec_query]
    unfold routeFirst joinFirst
    split <;> simp <;> exact ih _

private theorem route_budget {A : Type} (P : OracleComp RawSHA A)
    (outside : ByteArray → BindingDigest) (dst : ByteArray) (q : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (simulateQ (routeFirst outside dst) P) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing q with
  | pure _ => simp
  | query_bind key next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [simulateQ_bind, simulateQ_spec_query, routeFirst]
    split
    · simp only [pure_bind]
      exact (ih _ _ (budget.2 _)).mono (by simp)
    · rw [isQueryBoundP_query_bind_iff]
      exact ⟨budget.1, fun w => ih w _ (budget.2 _)⟩

private theorem score_read {A : Type} (P : OracleComp SeedOracle A) (pick : A → BindingDigest)
    (words : SeedTable) : pick (run P words) ∈ visitSet
      (P >>= fun a => SeedOracle.query (pick a)) words := by
  induction P using OracleComp.inductionOn with
  | pure _ => exact Finset.mem_insert_self ..
  | query_bind d next ih =>
    rw [bind_assoc]
    exact Finset.mem_insert_of_mem (ih (words d))

def viewAt (H : PublicSHA) (i : Fin 3) (text : ByteArray) :=
  bbsScalarView (toFieldWord (fixedExpand H text (mixedScalarDST i)))

/-- All expansions see the same b0 cell before and after the replay. -/
theorem seed_unchanged (outside : PublicSHA) (i : Fin 3) (c : SeedTable) (text : ByteArray) :
    joinFirst outside (mixedScalarDST i) c (b0Key text (mixedScalarDST i)) =
      outside (b0Key text (mixedScalarDST i)) := by
  unfold joinFirst
  split
  · rfl
  · rename_i seed h
    exact (b0Key_ne_blockKey text _ _ 1 ((readFirst_spec _ _ seed).mp h)).elim

/-- Updating the seed table used in the count is exactly the one-cell
change of the physical public table, including direct reads. -/
theorem real_replay (outside : PublicSHA) (i : Fin 3) (c : SeedTable)
    (text : ByteArray) (w : BindingDigest) :
    joinFirst outside (mixedScalarDST i)
      (Function.update c (outside (b0Key text (mixedScalarDST i))) w) =
    changeFirst (joinFirst outside (mixedScalarDST i) c) i text w := by
  rw [join_update, changeFirst, cell, firstAddress, seed_unchanged]

/-- At each original the compatible condition compares the exact scalar
computed by public recomputation, rather than a separately sampled reply. -/
theorem publicScalar_fewPartners {A : Type} (P : OracleComp RawSHA A) (outside : PublicSHA)
    (i : Fin 3) (score : A → Bool) (msg : A → ByteArray) (q h : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) :
    let dst := mixedScalarDST i
    let H := joinFirst outside dst
    let out := fun b => run P (H b)
    let acc := Finset.univ.filter fun b => score (out b) = true
    let pick := fun b => outside (b0Key (msg (out b)) dst)
    let scalar := fun b w => viewAt (changeFirst (H b) i (msg (out b)) w) i (msg (out b))
    let rare := acc.filter fun c =>
      (usable acc pick (fun x w => scalar x w ≠ scalar x (x (pick x))) c).card ≤ h
    Fintype.card BindingDigest * rare.card ≤
      Fintype.card SeedTable * (q+1) * (bbsFiberBound+h) := by
  intro dst H out acc pick scalar rare
  let client := simulateQ (routeFirst outside dst) P
  let key := fun a => outside (b0Key (msg a) dst)
  let witness := client >>= fun a => SeedOracle.query (key a)
  have spent : IsQueryBoundP witness (fun _ => True) (q+1) :=
    isQueryBoundP_bind (route_budget P outside dst q budget) fun a _ => by
      rw [isQueryBoundP_iff_isChargeBound]
      change PFunctor.FreeM.IsChargeBound (liftM (SeedOracle.query (key a))) _ 1
      rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
      decide
  have reached (b : SeedTable) (_ : b ∈ acc) : pick b ∈ visitSet witness b := by
    change key (run P (joinFirst outside dst b)) ∈ visitSet witness b
    rw [← route_exact P outside dst b]
    exact score_read client key b
  exact projected_auxiliary_centers witness (q+1) spent 0 acc pick reached scalar bbsFiberBound h
    (fun c _ => scalarReplay_fiber (H c) i (msg (out c)) _)

private theorem score_of_usable {K W A : Type} [Fintype K] [Fintype W]
    [DecidableEq K] [DecidableEq W] (out : (K → W) → A) (score : A → Bool)
    (pick : (K → W) → K) (compatible : (K → W) → W → Prop)
    (c : K → W) (w : W)
    (hit : w ∈ usable (Finset.univ.filter fun b => score (out b) = true) pick compatible c) :
    score (out (Function.update c (pick c) w)) = true ∧
      pick (Function.update c (pick c) w) = pick c ∧ compatible c w := by
  obtain ⟨alt, diff⟩ := (mem_usable _ _ _ _ _).mp hit
  obtain ⟨_, ha, hs⟩ := (Finset.mem_filter.mp alt).2
  exact ⟨(Finset.mem_filter.mp ha).2, hs, diff⟩

/-- Pairing at a seed has one additional obligation. Either the physical
replay still scores at the exact input with a changed scalar, or the two
different b0 preimages have the same digest in the original SHA table. -/
theorem publicScalar_partner {A : Type} (P : OracleComp RawSHA A) (outside : PublicSHA)
    (i : Fin 3) (score : A → Bool) (msg : A → ByteArray)
    (c : SeedTable) (w : BindingDigest) :
    let dst := mixedScalarDST i
    let H := joinFirst outside dst
    let out := fun b => run P (H b)
    let acc := Finset.univ.filter fun b => score (out b) = true
    let pick := fun b => outside (b0Key (msg (out b)) dst)
    let scalar := fun b a => viewAt (changeFirst (H b) i (msg (out b)) a) i (msg (out b))
    let old := msg (out c)
    let replay := changeFirst (H c) i old w
    let next := run P replay
    w ∈ usable acc pick (fun x a => scalar x a ≠ scalar x (x (pick x))) c →
    score next = true ∧
      ((msg next = old ∧ viewAt replay i (msg next) ≠ viewAt (H c) i old) ∨
       (b0Key (msg next) dst ≠ b0Key old dst ∧ H c (b0Key (msg next) dst) = H c (b0Key old dst))) := by
  intro dst H out acc pick scalar old replay next hit
  obtain ⟨scoreNext, hs, diff⟩ := score_of_usable out score pick
    (fun x a => scalar x a ≠ scalar x (x (pick x))) c w hit
  have sameOut : out (Function.update c (pick c) w) = next :=
    congrArg (run P) (real_replay outside i c old w)
  rw [sameOut] at scoreNext
  refine ⟨scoreNext, ?_⟩
  by_cases same : msg next = old
  · left
    refine ⟨same, ?_⟩
    have central : changeFirst (H c) i old (c (pick c)) = H c := by
      rw [← real_replay outside i c old (c (pick c))]
      change H (Function.update c (pick c) (c (pick c))) = H c
      simp
    rw [same]
    change viewAt replay i old ≠ viewAt (changeFirst (H c) i old (c (pick c))) i old at diff
    rwa [central] at diff
  · right
    refine ⟨fun h => same (b0Key_injective dst h), ?_⟩
    change outside (b0Key (msg (out (Function.update c (pick c) w))) dst) = outside (b0Key old dst) at hs
    rw [sameOut] at hs
    exact (seed_unchanged outside i c (msg next)).trans
      (hs.trans (seed_unchanged outside i c old).symm)

end DeviceBinding.SharedShaReplay.FourEntry

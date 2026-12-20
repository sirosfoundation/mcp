-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkPairLaw

/-! Probability form of the same-address replay inequality. The external
index is a uniformly sampled original digest table and replacement word.
Queries and signing replies shared between the passes keep their joint law. -/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec SharedShaXmd Rewinding Socket CanonicalFourSlot

set_option maxRecDepth 3500
set_option exponentiation.threshold 1024

private def bothGood {Key Word : Type} [Fintype Key] [Fintype Word] [DecidableEq Key] [DecidableEq Word]
    (acc : Finset (Key → Word)) (pick : (Key → Word) → Key) (x : (Key → Word) × Word) : Prop :=
  x.1 ∈ acc ∧ x.2 ∈ Counting.alternatives acc pick x.1

private theorem changedPairs_card {Key Word : Type} [Fintype Key] [Fintype Word]
    [DecidableEq Key] [DecidableEq Word] (acc : Finset (Key → Word)) (pick : (Key → Word) → Key) :
    (Finset.univ.filter (fun x : (Key → Word) × Word =>
      x.1 ∈ acc ∧ x.2 ∈ Counting.alternatives acc pick x.1)).card =
      ∑ c ∈ acc, (Counting.alternatives acc pick c).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun x _ => ⟨x.1,x.2⟩)
  · intro x hx
    exact Finset.mem_sigma.mpr (Finset.mem_filter.mp hx).2
  · intro x _ y _ h
    cases x
    cases y
    cases h
    rfl
  · rintro ⟨c,w⟩ h
    exact ⟨(c,w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mp h⟩, rfl⟩

private theorem pairRate {Key Word : Type} [Fintype Key] [Fintype Word] [DecidableEq Key] [DecidableEq Word]
    [Nonempty Word] [SampleableType ((Key → Word) × Word)]
    (acc : Finset (Key → Word)) (pick : (Key → Word) → Key) (q : Nat)
    (bound : Fintype.card Word * acc.card ^ 2 ≤
      (Fintype.card (Key → Word) * q) * ((∑ c ∈ acc, (Counting.alternatives acc pick c).card) + acc.card)) :
    let draw := ($ᵗ ((Key → Word) × Word) : ProbComp _)
    let e := (Pr{let x ← draw}[x.1 ∈ acc]).toReal
    let p := (Pr{let x ← draw}[bothGood acc pick x]).toReal
    e ^ 2 ≤ (q : ℝ) * (p + e / Fintype.card Word) := by
  classical
  let T := Key → Word
  let M := Fintype.card T
  let N := Fintype.card Word
  let w := ∑ c ∈ acc, (Counting.alternatives acc pick c).card
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have orig : (Finset.univ.filter (fun x : T × Word => x.1 ∈ acc)).card = acc.card * N := by
    have eq : (Finset.univ.filter (fun x : T × Word => x.1 ∈ acc)) = acc ×ˢ Finset.univ := by ext x; simp
    rw [eq, Finset.card_product]
    rfl
  dsimp only
  simp only [SampleableType.prEvent_uniformSample, Fintype.card_prod,
    ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_mul, ENNReal.toReal_mul]
  have changed : (Finset.univ.filter (bothGood acc pick)).card = w := by
    calc
      _ = (Finset.univ.filter (fun x : (Key → Word) × Word => x.1 ∈ acc ∧ x.2 ∈ Counting.alternatives acc pick x.1)).card := by
        apply congrArg Finset.card
        ext x
        simp [bothGood]
      _ = _ := changedPairs_card acc pick
  rw [orig, changed]
  push_cast
  change ((acc.card : ℝ) * N / (M * N)) ^ 2 ≤ q * ((w : ℝ) / (M * N) + ((acc.card : ℝ) * N / (M * N)) / N)
  have hc : (N : ℝ) * (acc.card : ℝ)^2 ≤ (M * (q : ℝ)) * ((w : ℝ) + acc.card) := by exact_mod_cast bound
  field_simp [hm.ne', hn.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (le_of_lt hn)]

private noncomputable def rate (P : ProbComp Bool) := (Pr{let b ← P}[b = true]).toReal

private theorem average_query (n : Nat) (next : Fin (n+1) → ProbComp Bool) :
    rate (liftM (unifSpec.query n) >>= next) = (∑ i, rate (next i)) / (n+1 : Nat) := by
  unfold rate
  rw [prEvent_bind_eq_sum_fintype, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (prEvent_ne_top _) (prEvent_ne_top _))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prEvent_liftM_query_eq_card_div]
  have one : (Finset.univ.filter (fun x : unifSpec.Range n => x = i)) = {i} := by ext x; simp
  rw [one, Finset.card_singleton]
  simp [ENNReal.toReal_mul, ENNReal.toReal_add, div_eq_inv_mul]

/-- A mixture of fixed environments retains the quadratic bound. This uses
the actual sampling program for the environment and permits arbitrary
dependence between its signing table and its wallet response table. -/
private theorem mixRate {S : Type} (draw : ProbComp S) (first second : S → ProbComp Bool)
    (Q N : ℝ)
    (bound : ∀ s ∈ support draw, rate (first s)^2 ≤ Q * (rate (second s) + rate (first s)/N)) :
    rate (draw >>= first)^2 ≤ Q * (rate (draw >>= second) + rate (draw >>= first)/N) := by
  induction draw using OracleComp.inductionOn with
  | pure s =>
    simpa only [pure_bind] using bound s (by simp)
  | query_bind n next ih =>
    let e := fun i => rate (next i >>= first)
    let p := fun i => rate (next i >>= second)
    have localBound i : e i ^ 2 ≤ Q * (p i + e i / N) :=
      ih i fun s hs => bound s ((mem_support_bind_iff _ _ _).mpr ⟨i, mem_support_query n i, hs⟩)
    have cs : (∑ i, e i)^2 ≤ ((n+1 : Nat) : ℝ) * ∑ i, e i^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ => 1) e
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div] at total
    simp only [bind_assoc, average_query]
    change ((∑ i, e i) / ((n+1 : Nat) : ℝ))^2 ≤
      Q * ((∑ i, p i) / ((n+1 : Nat) : ℝ) + ((∑ i, e i) / ((n+1 : Nat) : ℝ))/N)
    let count : ℝ := ((n+1 : Nat) : ℝ)
    have positive : 0 < count := by dsimp [count]; positivity
    have combined := cs.trans (mul_le_mul_of_nonneg_left total positive.le)
    calc
      _ = (∑ i, e i)^2 / count^2 := div_pow ..
      _ ≤ (count * (Q * ((∑ i, p i) + (∑ i, e i)/N))) / count^2 := by gcongr
      _ = _ := by
        change count * (Q * ((∑ i, p i) + (∑ i, e i) / N)) / count ^ 2 =
          Q * ((∑ i, p i)/count + ((∑ i, e i)/count)/N)
        field_simp [positive.ne']

abbrev Sample := DigestWords × Prefix128
abbrev PairReport (A : Type) := Sample × A × A

def firstGood {A : Type} (score : DigestWords → A → Bool) (r : PairReport A) : Bool :=
  score r.1.1 r.2.1

def replayWords {A : Type} (root : A → BindingDigest) (x : Sample) (a : A) :=
  Function.update x.1 (root a) x.2

def changedGood {A : Type} (root : A → BindingDigest) (score : DigestWords → A → Bool)
    (r : PairReport A) : Bool :=
  firstGood score r && decide (r.1.2 ≠ r.1.1 (root r.2.1)) &&
    score (replayWords root r.1 r.2.1) r.2.2 && decide (root r.2.2 = root r.2.1)

def readPair {A : Type} (root : A → BindingDigest) (F : DigestWords → A) (x : Sample) : PairReport A :=
  (x,F x.1,F (replayWords root x (F x.1)))

private theorem tableRate {A : Type} (root : A → BindingDigest) (score : DigestWords → A → Bool)
    (F : DigestWords → A) (q : Nat)
    (bound : let acc := Finset.univ.filter fun c => score c (F c)
             let pick := fun c => root (F c)
             Fintype.card Prefix128 * acc.card ^ 2 ≤
               Fintype.card DigestWords * q * ((∑ c ∈ acc, (Counting.alternatives acc pick c).card) + acc.card)) :
    let draw := ($ᵗ Sample : ProbComp _)
    rate ((firstGood score ∘ readPair root F) <$> draw)^2 ≤ q *
      (rate ((changedGood root score ∘ readPair root F) <$> draw) +
       rate ((firstGood score ∘ readPair root F) <$> draw) / Fintype.card Prefix128) := by
  let acc := Finset.univ.filter fun c => score c (F c)
  let pick := fun c => root (F c)
  have h := pairRate acc pick q bound
  dsimp only at h ⊢
  simp only [rate, prEvent_map]
  have a : (fun x : Sample => (firstGood score ∘ readPair root F) x = true) =
      fun x => x.1 ∈ acc := by
    funext x
    simp [firstGood,readPair,acc]
  have b : (fun x : Sample => (changedGood root score ∘ readPair root F) x = true) =
      bothGood acc pick := by
    funext x
    simp only [Function.comp_apply, changedGood, Bool.and_eq_true, decide_eq_true_eq]
    simp [firstGood, readPair, replayWords, bothGood, Counting.alternatives, acc, pick, and_assoc]
  rw [a,b]
  exact h

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Two physical signed runs on a uniform canonical SHAKE table and a single
fresh replacement word. Return both outputs/logs and the sampled index for
scoring. The prover and signer see only their own original oracle ports. -/
noncomputable def signedPairExperiment {Out : Type} (secret : P256Scalar)
    (shaFn : ByteArray → BindingDigest) (outside : ByteArray → Prefix128) (P : OracleComp Client Out)
    (root : Out × SigningLog → BindingDigest) (initialLog : SigningLog) : ProbComp (PairReport (Out × SigningLog)) :=
  (simulateQ (Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ shaFn) secret)
    (do let x ← liftComp ($ᵗ Sample) Physical
        Prod.mk x <$> physicalPair shaFn (joinedShake outside x.1) P
          (fun z => (joinedShake outside (replayWords root x z), P)))).run' initialLog

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- If ε is original registered acceptance and η is changed, same-address
registered acceptance on both physical runs, then ε² ≤ (q+1)(η+ε/2^128).
The signer uses the same fixed SHA function throughout. This is a replay
availability result, prior to the auxiliary transfer/link and PA evidence. -/
theorem signedPair_acceptance (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client Out) (q : Nat)
    (budget : IsQueryBoundP P asksShake q) (initialLog : SigningLog)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (parsed : ParsedBindingTail pg v) :
    let root := fun z : Out × SigningLog => selectedRoot pg v shaFn parsed z.1
    let score := fun words (z : Out × SigningLog) => registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
      (fixedObservation (profile := profile) pg v shaFn (joinedShake outside words) parsed z.1,z.2)
    let run := signedPairExperiment secret shaFn outside P root initialLog
    let e := (Pr{let z ← run}[firstGood score z = true]).toReal
    let p := (Pr{let z ← run}[changedGood root score z = true]).toReal
    e ^ 2 ≤ ((q+1 : Nat) : ℝ) * (p + e / (2 ^ 128 : Nat)) := by
  let root := fun z : Out × SigningLog => selectedRoot pg v shaFn parsed z.1
  let score := fun words (z : Out × SigningLog) => registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    (fixedObservation (profile := profile) pg v shaFn (joinedShake outside words) parsed z.1,z.2)
  let draw : ProbComp Sample := $ᵗ Sample
  obtain ⟨keys, law⟩ := physicalPair_eager secret shaFn outside P draw Prod.fst (replayWords root) initialLog
  let env := do
    let table ← Signing.Table.prefill (Signing.Table.drawAt p256XModOrder p256Generator
      (InnerDigestSigning.p256Representative ∘ shaFn) secret) keys (fun _ => none)
    fixedTape.eagerTable (signedFamily (fun k => (table k).getD none) shaFn outside P)
  let run := signedPairExperiment secret shaFn outside P root initialLog
  have events : run =ᵈ (env >>= fun F => readPair root F <$> draw) := by
    simpa only [run, signedPairExperiment, env, draw, readPair, Function.comp_def, bind_assoc, map_eq_bind_pure_comp] using law
  let first := fun F => (firstGood score ∘ readPair root F) <$> draw
  let second := fun F => (changedGood root score ∘ readPair root F) <$> draw
  have original : (firstGood score <$> run) =ᵈ (env >>= first) := by
    simpa only [first, map_bind, Functor.map_map, Function.comp_def] using events.map (firstGood score)
  have replay : (changedGood root score <$> run) =ᵈ (env >>= second) := by
    simpa only [second, map_bind, Functor.map_map, Function.comp_def] using events.map (changedGood root score)
  have mix := mixRate env first second (q+1 : Nat) (Fintype.card Prefix128)
    (fun F hf => by
      obtain ⟨table, _, supported⟩ := (mem_support_bind_iff _ _ _).mp hf
      exact tableRate root score F (q+1) (signedFamily_oneWord_count (profile := profile)
        pg v (fun k => (table k).getD none) shaFn outside P q budget GT HT valid k schemaWidth nonce parsed F supported))
  unfold rate at mix
  rw [← original.prEvent_eq (· = true), ← replay.prEvent_eq (· = true), prEvent_map, prEvent_map] at mix
  rw [show Fintype.card Prefix128 = 2^128 from Fintype.card_fin _] at mix
  exact mix

/-- Average the two observations of the same experiment over an independently
sampled environment, preserving the quadratic replay inequality. -/
theorem mix_pair_success {S C : Type} (draw : ProbComp S) (client : S → ProbComp C)
    (first second : C → Bool) (Q N : ℝ)
    (bound : ∀ s ∈ support draw,
      (Pr{let c ← client s}[first c = true]).toReal ^ 2 ≤
        Q * ((Pr{let c ← client s}[second c = true]).toReal +
             (Pr{let c ← client s}[first c = true]).toReal / N)) :
    (Pr{let c ← draw >>= client}[first c = true]).toReal ^ 2 ≤
      Q * ((Pr{let c ← draw >>= client}[second c = true]).toReal +
           (Pr{let c ← draw >>= client}[first c = true]).toReal / N) := by
  have law := mixRate draw (fun s => first <$> client s) (fun s => second <$> client s) Q N
    (fun s hs => by simpa only [rate, prEvent_map] using bound s hs)
  simpa only [rate, ← map_bind, prEvent_map] using law

end DeviceBinding.SharedShaReplay.ShakeFork

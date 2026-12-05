-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsSeeds
import DeviceBinding.AuxiliaryPreNonceIssuance

/-! # The BBS replay search on the retained original

The joint experiment draws a BBS seed table `s`, runs the registered search
at `bbsOutside outside s`, and keeps the joint private family `G`. The
retained original is `(G (w, s)).1.1`: the very record of the SHAKE search.

A BBS replay changes only the seed at `d`, the `b0` digest of the original's
BBS payload. It reruns the same private tape on the same public world, SHAKE
table, device secret, initial signing log and issuance outcome. A replay
word passes when the replay scores, returns to the seed `d`, and changes the
BLS scalar challenge. A passing replay gives a compatible BBS pair with the
retained original, or an explicit collision of `b0` on two different BBS
payloads under the fixed table.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork ShakeFork.Counting Rewinding Socket CanonicalFourSlot AuxiliaryXmd AuxiliaryTrials

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps
local notation "Joint" => World limbs cfg.reps × SeedTable → PhysicalReport Obs Obs

/-- The registered BBS hash-to-scalar payload of an output. -/
def bbsPayload (o : Out) : ByteArray := (registeredScalarAddress pg v 0 o).2

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem bbsPayload_eq (o : Out) : bbsPayload pg v o =
    (v.scalar 0).payload ((v.scalar 0).statement o)
      ((v.scalar 0).fs.firstMsg ((v.scalar 0).statement o) ((v.scalar 0).proof o)) := rfl

/-- The `b0` digest of the BBS payload of a report's original pass. -/
def bbsSeedOf (outside : ByteArray → BindingDigest) (w : World limbs cfg.reps) (r : PhysicalReport Obs Obs) :
    BindingDigest :=
  sha outside w (b0Key (bbsPayload pg v r.1.1.1.output) bbsTag)

/-- Test one replacement BBS first block against the original seed table `s`. -/
def bbsTest (outside : ByteArray → BindingDigest) (score : Obs × SigningLog → Bool) (G : Joint)
    (w : World limbs cfg.reps) (s : SeedTable) : BindingDigest → Bool :=
  partnerTest (fun b => G (w, b)) (fun r => score r.1.1) (bbsSeedOf pg v outside w)
    (bbsProject (sha outside w)) s

/-- The replay's original-pass view at replacement block `β`. -/
def bbsReplay (outside : ByteArray → BindingDigest) (G : Joint) (w : World limbs cfg.reps) (s : SeedTable)
    (β : BindingDigest) : Obs :=
  (G (w, Function.update s (bbsSeedOf pg v outside w (G (w, s))) β)).1.1.1

/-- The second BBS proof returned by the first passing replay word. -/
def bbsSecond (outside : ByteArray → BindingDigest) (score : Obs × SigningLog → Bool) (G : Joint)
    (w : World limbs cfg.reps) (s : SeedTable) {V : Nat} (ys : Fin V → BindingDigest) :
    Option (v.scalar 0).Proof :=
  (firstPassing (bbsTest pg v outside score G w s) ys).map fun β =>
    (v.scalar 0).proof (bbsReplay pg v outside G w s β).output

/-- A passing replay whose BBS payload differs from the original's but has
the same `b0` digest under the fixed table: an explicit SHA-256 collision on
two `b0` inputs with different messages. -/
def BbsB0Collision (outside : ByteArray → BindingDigest) (score : Obs × SigningLog → Bool) (G : Joint)
    (w : World limbs cfg.reps) (s : SeedTable) {V : Nat} (ys : Fin V → BindingDigest) : Prop :=
  ∃ β, firstPassing (bbsTest pg v outside score G w s) ys = some β ∧
    let p := bbsPayload pg v (G (w, s)).1.1.1.output
    let p' := bbsPayload pg v (bbsReplay pg v outside G w s β).output
    p' ≠ p ∧ sha outside w (b0Key p' bbsTag) = sha outside w (b0Key p bbsTag)

/-- An accepted registered score accepts the original BBS proof at the
observed scalar challenge. -/
theorem registeredScore_bbs (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat)
    (nonce : ByteArray) (o : Obs × SigningLog)
    (accepted : registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce o = true) :
    (v.scalar 0).fs.checks ((v.scalar 0).statement o.1.output) ((v.scalar 0).proof o.1.output) = true ∧
      (v.scalar 0).fs.chal ((v.scalar 0).statement o.1.output) ((v.scalar 0).proof o.1.output) = o.1.scalars 0 := by
  classical
  simp only [registeredScore, innerScore, nativeAccepts, Bool.and_eq_true, List.all_eq_true] at accepted
  have slot := accepted.2 0 (List.mem_finRange _)
  have zero : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
  rw [zero] at slot
  simp only [nativeCheckAt, Fin.lastCases_castSucc, Star.CompactFS.accepts,
    Bool.and_eq_true, decide_eq_true_eq] at slot
  exact slot

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The BBS scalar of a fixed observation on the seeded table is the projected
first block at its `b0` seed. -/
theorem fixed_bbs_scalar (fits : limbs * cfg.reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (s : SeedTable) (w : World limbs cfg.reps) (shake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (o : Out) :
    (fixedObservation (profile := profile) pg v (sha (bbsOutside outside s) w) shake parsed o).scalars 0 =
      bbsProject (sha outside w) (sha outside w (b0Key (bbsPayload pg v o) bbsTag))
        (s (sha outside w (b0Key (bbsPayload pg v o) bbsTag))) := by
  have address : registeredScalarAddress pg v 0 o = (bbsTag, bbsPayload pg v o) := rfl
  simp only [fixedObservation, address, sha_bbsOutside fits, joined_expand, bbsProject]

/-- A passing BBS replay of the retained original gives a compatible BBS pair
with that original, or a `b0` collision on two different BBS payloads. -/
theorem bbs_pair_or_collision (fits : limbs * cfg.reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (wallet : OracleComp Client Out) (log : SigningLog) (x : Sample) (G : Joint)
    (hG : let pass := observePublicPass (profile := profile) pg v parsed wallet
      G ∈ support (jointOutputs outside secret (joinedShake outsideShake x.1)
        (physicalReportClient pass (registeredChoice outsideShake x pass)) log))
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (w : World limbs cfg.reps) (s : SeedTable) {V : Nat} (ys : Fin V → BindingDigest)
    (scored : registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (G (w, s)).1.1 = true)
    (β : BindingDigest)
    (found : firstPassing (bbsTest pg v outside (registeredScore (profile := profile) pg v GT HT valid k
      schemaWidth nonce) G w s) ys = some β) :
    BbsPairAt pg v (G (w, s)).1.1.1 ((v.scalar 0).proof (bbsReplay pg v outside G w s β).output) ∨
      BbsB0Collision pg v outside (registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce)
        G w s ys := by
  classical
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
  let d := bbsSeedOf pg v outside w (G (w, s))
  let s' := Function.update s d β
  have test := firstPassing_sound _ ys β found
  simp only [bbsTest, partnerTest, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨⟨⟨_, hscore⟩, haddr⟩, hproj⟩ := test
  change score (G (w, s')).1.1 = true at hscore
  change bbsSeedOf pg v outside w (G (w, s')) = d at haddr
  change bbsProject (sha outside w) d β ≠ bbsProject (sha outside w) d (s d) at hproj
  have supported (t : SeedTable) := jointOutputs_at_support outside secret (joinedShake outsideShake x.1) _ log G hG t
  have orgObs := (supported_observations (profile := profile) pg v (bbsOutside outside s) secret outsideShake x
    parsed wallet log (fun w' => G (w', s)) w (supported s)).1
  have repObs := (supported_observations (profile := profile) pg v (bbsOutside outside s') secret outsideShake x
    parsed wallet log (fun w' => G (w', s')) w (supported s')).1
  have orgScalar : (G (w, s)).1.1.1.scalars 0 = bbsProject (sha outside w) d (s d) := by
    rw [orgObs]
    exact fixed_bbs_scalar pg v fits outside s w _ parsed _
  have repScalar : (G (w, s')).1.1.1.scalars 0 = bbsProject (sha outside w) d β := by
    rw [repObs, fixed_bbs_scalar pg v fits outside s' w _ parsed _]
    change bbsProject (sha outside w) (bbsSeedOf pg v outside w (G (w, s')))
      (s' (bbsSeedOf pg v outside w (G (w, s')))) = _
    rw [haddr]
    simp only [s', Function.update_self]
  obtain ⟨orgChecks, orgChal⟩ := registeredScore_bbs (profile := profile) pg v GT HT valid k schemaWidth nonce _ scored
  obtain ⟨repChecks, repChal⟩ := registeredScore_bbs (profile := profile) pg v GT HT valid k schemaWidth nonce _ hscore
  by_cases same : bbsPayload pg v (G (w, s')).1.1.1.output = bbsPayload pg v (G (w, s)).1.1.1.output
  · left
    rw [bbsPayload_eq, bbsPayload_eq] at same
    obtain ⟨stmt, first⟩ := (v.scalar 0).payload_inj _ _ _ _ same
    change (v.scalar 0).fs.TranscriptPair ((v.scalar 0).statement (G (w, s)).1.1.1.output)
      ((v.scalar 0).proof (G (w, s)).1.1.1.output) ((v.scalar 0).proof (G (w, s')).1.1.1.output)
    rw [stmt] at first repChecks repChal
    refine ⟨orgChecks, repChecks, first.symm, ?_⟩
    rw [orgChal, repChal, orgScalar, repScalar]
    exact fun h => hproj h.symm
  · right
    refine ⟨β, found, same, ?_⟩
    exact haddr

private theorem test_words {K W A V : Type} [Fintype K] [Fintype W]
    [DecidableEq K] [DecidableEq W] [DecidableEq V]
    (out : (K → W) → A) (score : A → Bool) (address : A → K) (project : K → W → V) (c : K → W) :
    let acc := Finset.univ.filter fun t => score (out t) = true
    let pick := fun t => address (out t)
    (Finset.univ.filter fun w => partnerTest out score address project c w = true) =
      usable acc pick (fun t w => project (pick t) w ≠ project (pick t) (t (pick t))) c := by
  ext w
  simp [partnerTest, mem_usable, alternatives, and_assoc]

private theorem firstPassing_miss {W : Type} [Fintype W] [DecidableEq W] [SampleableType W]
    (test : W → Bool) (h T : Nat) (many : h < (Finset.univ.filter fun w => test w = true).card) :
    Pr{let xs ← $ᵗ (Fin T → W)}[firstPassing test xs = none] ≤ searchTail (Fintype.card W) h T := by
  classical
  rw [SampleableType.prEvent_uniformSample, count_misses, Fintype.card_fun, Fintype.card_fin]
  unfold searchTail
  push_cast
  apply ENNReal.div_le_div_right
  exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le_sub_left many _) T

private theorem scale_probability {M N a b : Nat} (hm : 0 < M) (hn : 0 < N)
    (bound : N*a ≤ M*b) : (a : ENNReal) / M ≤ (b : ENNReal) / N := by
  have m : (0 : ℝ) < M := by exact_mod_cast hm
  have n : (0 : ℝ) < N := by exact_mod_cast hn
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  apply (div_le_div_iff₀ m n).mpr
  exact_mod_cast (show a*N ≤ b*M by simpa only [Nat.mul_comm] using bound)

/-- The BBS replay loss: a scarcity allowance for the private client's
`q` SHA calls and a finite-search tail for `V` replacement words. -/
noncomputable def bbsAllowance (q h V : Nat) : ENNReal :=
  (((q+1) * (bbsFiberBound+h) : Nat) : ENNReal) / (Fintype.card BindingDigest : Nat) +
    searchTail (Fintype.card BindingDigest) h V

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- At every public world and supported joint family, a scoring original runs
out of passing BBS replay words with probability at most `bbsAllowance`,
over the original seed table and the replay words. -/
theorem bbs_search_miss (fits : limbs * cfg.reps ≤ 65536) (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : OracleComp Client ((Obs × SigningLog) × (Obs × SigningLog))) (log : SigningLog) (q : Nat)
    (budget : PFunctor.FreeM.IsChargeBound client clientShaCharge q)
    (G : Joint) (hG : G ∈ support (jointOutputs outside secret shake client log))
    (score : Obs × SigningLog → Bool) (w : World limbs cfg.reps) (h V : Nat) :
    Pr{let z ← (do let s ← $ᵗ SeedTable; let ys ← $ᵗ (Fin V → BindingDigest); pure (s, ys))}[
      score (G (w, z.1)).1.1 = true ∧ firstPassing (bbsTest pg v outside score G w z.1) z.2 = none] ≤
      bbsAllowance q h V := by
  classical
  obtain ⟨raw, spent, law⟩ := joint_private_tape outside secret shake client log budget G hG
  let R := sha outside w
  have out (b : SeedTable) : AuxiliaryTransfer.run raw (joinFirst R bbsTag b) = G (w, b) := by
    rw [← sha_bbsOutside fits]
    exact law w b
  let F := fun b : SeedTable => G (w, b)
  let rare := bbsRare R F (fun r => score r.1.1) (fun r => bbsPayload pg v r.1.1.1.output) h
  have count := bbs_raw_few_partners raw R (fun r => score r.1.1) (fun r => bbsPayload pg v r.1.1.1.output) q h spent
  have same : (fun b => AuxiliaryTransfer.run raw (joinFirst R bbsTag b)) = F := funext out
  rw [same] at count
  have scarce : Pr{let s ← $ᵗ SeedTable}[s ∈ rare] ≤
      (((q+1) * (bbsFiberBound+h) : Nat) : ENNReal) / (Fintype.card BindingDigest : Nat) := by
    rw [SampleableType.prEvent_uniformSample]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact scale_probability Fintype.card_pos Fintype.card_pos (count.trans_eq (Nat.mul_assoc ..))
  have tail : ∀ s ∈ support ($ᵗ SeedTable), ¬ s ∈ rare →
      Pr{let z ← (do let ys ← $ᵗ (Fin V → BindingDigest); pure (s, ys))}[
        score (G (w, z.1)).1.1 = true ∧ firstPassing (bbsTest pg v outside score G w z.1) z.2 = none] ≤
      searchTail (Fintype.card BindingDigest) h V := by
    intro s _ regular
    have attach : (do let ys ← $ᵗ (Fin V → BindingDigest); pure (s, ys)) =
        Prod.mk s <$> ($ᵗ (Fin V → BindingDigest) : ProbComp _) := (map_eq_bind_pure_comp ..).symm
    rw [attach, prEvent_map]
    by_cases accepted : score (G (w, s)).1.1 = true
    · have many : h < (Finset.univ.filter fun β => bbsTest pg v outside score G w s β = true).card := by
        unfold bbsTest
        rw [test_words]
        by_contra few
        simp only [bbsSeedOf, not_lt] at few
        apply regular
        simp only [rare, bbsRare, F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨accepted, few⟩
      simpa only [Function.comp_def, accepted, true_and] using
        firstPassing_miss (bbsTest pg v outside score G w s) h V many
    · simp [accepted]
  exact (prEvent_bind_le_prEvent_add_of_support _ _ (fun s => s ∈ rare) _ tail).trans
    (add_le_add scarce le_rfl)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

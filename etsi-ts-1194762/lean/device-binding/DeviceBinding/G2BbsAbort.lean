-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2BbsCore
import DeviceBinding.G2ScalarSlots

/-! # The honest full-vector BBS stage and its fresh-root abort bound

The stage uses the registered slot-0 scalar key and keeps its raw XMD word in
the common cache, including on an abort after the lookup. -/

namespace DeviceBinding.AcceptedTranscript.G2

open BbsVectorPrivacy CanonicalFourSlot Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L U N : Nat} {Device : Type}

/-- The registered statement changes only as prescribed by the full-vector
first message. The layout refers to the same committed signed positions. -/
structure BbsStatementBuilder (req : BbsPortRequest L N)
    (v : Statement BLSScalar BlsG1 BlsG2 U N) where
  build : Announcements BlsG1 N → BbsPortStatement L N
  layout : ∀ a, BbsLayout req (build a) v
  abar : ∀ a, (build a).Abar = a.Abar
  bbar : ∀ a, (build a).Bbar = a.Bbar
  d : ∀ a, (build a).D = a.D

/-- The separate nonzero randomizers and the complete vector of scalar masks. -/
abbrev BbsCoins (U N : Nat) := (Nonzero BLSScalar × Nonzero BLSScalar) × Masks BLSScalar U N

abbrev BbsStageOutput (L N : Nat) := BbsPortStatement L N × Agm.Bbs.Proof BLSScalar

variable (req : BbsPortRequest L N) (v : Statement BLSScalar BlsG1 BlsG2 U N)
variable (w : Witness BLSScalar BlsG1 U N) (builder : BbsStatementBuilder req v)

/-- Serialize the full ordered vector under the registered scalar slot tag. -/
def bbsAttemptKey (coins : BbsCoins U N) : Key :=
  let a := first v w coins.1 coins.2
  scalarKey 0 (bbsPortPayload req (builder.build a) (firstPort a))

private noncomputable def bbsFinish (coins : BbsCoins U N) (word : FieldWord) : Option (BbsStageOutput L N) := by
  classical
  let a := first v w coins.1 coins.2
  let c := scalarAnswer word
  let z := respond w coins.1 c coins.2
  exact if ValidResponse v a c z then some (builder.build a, responseProof c z) else none

variable [SampleableType Device]

/-- One holder attempt with all its private coins fixed, against the registered cache. -/
noncomputable def bbsAttemptFromCoins (coins : BbsCoins U N) : ScalarRun Device (Option (BbsStageOutput L N)) := do
  let answer ← roStep (bbsAttemptKey req v w builder coins)
  return bbsFinish req v w builder coins answer.1

/-- Draw the holder coins, then enter the exact same stage used by the verifier proof. -/
noncomputable def bbsFromSampler (sample : ProbComp (BbsCoins U N)) : ScalarRun Device (Option (BbsStageOutput L N)) := do
  let coins ← StateT.lift sample
  bbsAttemptFromCoins req v w builder coins

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- Each returned proof verifies at its saved slot-0 reply. An attempt preserves
all earlier cache entries, including when its response check fails. -/
theorem bbsAttemptFromCoins_support (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (bp : pd.bp2 = v.bp₂) (pk : pd.W = v.pk) (x : BLSScalar) (rel : Related v x w)
    (coins : BbsCoins U N) (cache : Cache Key (FieldWord × Device))
    {z : Option (BbsStageOutput L N) × Cache Key (FieldWord × Device)}
    (supported : z ∈ support ((bbsAttemptFromCoins req v w builder coins).run cache)) :
    (∀ st proof, z.1 = some (st, proof) →
      ∃ answer, z.2 (scalarKey 0 (bbsPortPayload req st (bbsPortFirstMsg req st proof))) = some answer ∧
        (bbsPortFs req pd).accepts st proof (bbsScalarView answer.1) = true) ∧
    ∀ j reply, cache j = some reply → z.2 j = some reply := by
  classical
  simp only [bbsAttemptFromCoins, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨entry, hEntry, rfl⟩ := supported
  have hLookup := scalarStep_support _ _ hEntry
  refine ⟨fun st proof eq => ?_, hLookup.2⟩
  let a := first v w coins.1 coins.2
  let c := scalarAnswer entry.1.1
  let resp := respond w coins.1 c coins.2
  change (if ValidResponse v a c resp then some (builder.build a, responseProof c resp) else none) =
    some (st, proof) at eq
  split at eq
  · rename_i valid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    have verifies := honestCoreAccepts pd (builder.layout a) bp pk w x rel coins.1 c coins.2
      (builder.abar a) (builder.bbar a) (builder.d a) valid
    refine ⟨entry.1, ?_, ?_⟩
    · rw [verifies.2]
      exact hLookup.1
    · rw [← scalarAnswer_val entry.1.1]
      exact verifies.1
  · contradiction

/-- The same saved-reply and preservation facts hold when the holder samples
its full-vector coins before entering the scalar cache. -/
theorem bbsFromSampler_support (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (bp : pd.bp2 = v.bp₂) (pk : pd.W = v.pk) (x : BLSScalar) (rel : Related v x w)
    (sample : ProbComp (BbsCoins U N)) (cache : Cache Key (FieldWord × Device))
    {z : Option (BbsStageOutput L N) × Cache Key (FieldWord × Device)}
    (supported : z ∈ support ((bbsFromSampler req v w builder sample).run cache)) :
    (∀ st proof, z.1 = some (st, proof) →
      ∃ answer, z.2 (scalarKey 0 (bbsPortPayload req st (bbsPortFirstMsg req st proof))) = some answer ∧
        (bbsPortFs req pd).accepts st proof (bbsScalarView answer.1) = true) ∧
    ∀ j reply, cache j = some reply → z.2 j = some reply := by
  simp only [bbsFromSampler, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
    mem_support_bind_iff] at supported
  obtain ⟨coins, _, hs⟩ := supported
  exact bbsAttemptFromCoins_support req v w builder pd bp pk x rel coins cache hs

/-- The selected statement is exactly the registered builder's statement at
one actual full-vector first message. -/
theorem bbsFromSampler_fields (sample : ProbComp (BbsCoins U N))
    (start finish : Cache Key (FieldWord × Device)) (b : BbsStageOutput L N)
    (supported : (some b, finish) ∈ support ((bbsFromSampler req v w builder sample).run start)) :
    ∃ a : Announcements BlsG1 N, b.1 = builder.build a := by
  classical
  simp only [bbsFromSampler, bbsAttemptFromCoins, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at supported
  obtain ⟨coins, _, entry, _, he, _⟩ := supported
  dsimp only [bbsFinish] at he
  split at he
  · exact ⟨first v w coins.1 coins.2, congrArg Prod.fst (Option.some.inj he)⟩
  · cases he

/-- The probability budget for zero after an independent raw XMD response. -/
noncomputable def bbsChallengeZeroLoss : ℝ≥0∞ :=
  (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount

/-- The probability budget for a zero in one of the returned BBS scalars. -/
noncomputable def bbsResponseZeroLoss (U N : Nat) : ℝ≥0∞ :=
  ((3 + U + N : Nat) : ℝ≥0∞) / blsOrder

theorem bbsChallenge_zero_le :
    Pr{let word ← $ᵗ FieldWord}[scalarAnswer word = 0] ≤ bbsChallengeZeroLoss := by
  have he (word : FieldWord) : scalarAnswer word = 0 ↔ word.val % bbsScalarOrder = 0 := by
    rw [← ZMod.val_eq_zero, scalarAnswer_val]
    rfl
  rw [prEvent_congr _ _ _ he, SampleableType.prEvent_uniformSample, Fintype.card_fin]
  unfold bbsChallengeZeroLoss fieldWordCount
  refine ENNReal.div_le_div_right ?_ _
  have h := wordModulo_fibre_le bbsScalarOrder (0 : FieldWord)
  exact_mod_cast h

private abbrev ResponseIndex (U N : Nat) := Fin 3 ⊕ Fin U ⊕ Fin N

private def responseCoord (z : Masks BLSScalar U N) : ResponseIndex U N → BLSScalar
  | .inl 0 => z.1
  | .inl 1 => z.2.1
  | .inl 2 => z.2.2.1
  | .inr (.inl j) => z.2.2.2.1 j
  | .inr (.inr j) => z.2.2.2.2 j

private def shiftCoord (i : ResponseIndex U N) (t : BLSScalar) : Masks BLSScalar U N :=
  let shift (j : ResponseIndex U N) := if j = i then t else 0
  ⟨shift (.inl 0), shift (.inl 1), shift (.inl 2),
    fun j => shift (.inr (.inl j)), fun j => shift (.inr (.inr j))⟩

private theorem responseCoord_add (i : ResponseIndex U N) (y z : Masks BLSScalar U N) :
    responseCoord (y + z) i = responseCoord y i + responseCoord z i := by
  rcases i with j | (j | j)
  · fin_cases j <;> rfl
  · rfl
  · rfl

private theorem responseCoord_shiftCoord (i : ResponseIndex U N) (t : BLSScalar) :
    responseCoord (shiftCoord i t) i = t := by
  rcases i with j | (j | j)
  · fin_cases j <;> simp [responseCoord, shiftCoord]
  · simp [responseCoord, shiftCoord]
  · simp [responseCoord, shiftCoord]

private theorem responseCoord_uniform_zero (i : ResponseIndex U N) :
    Pr{let z ← $ᵗ (Masks BLSScalar U N)}[responseCoord z i = 0] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  let sample : ProbComp BLSScalar := (fun z : Masks BLSScalar U N => responseCoord z i) <$> ($ᵗ _)
  have hsame (t : BLSScalar) : Pr{let z ← sample}[z = 0] = Pr{let z ← sample}[z = t] := by
    have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (Equiv.addRight (shiftCoord i t)).bijective).prEvent_eq (fun z => responseCoord z i = t)
    rw [prEvent_map] at he
    change Pr{let z ← $ᵗ (Masks BLSScalar U N)}[responseCoord (z + shiftCoord i t) i = t] = _ at he
    rw [prEvent_congr _ _ (fun z => responseCoord z i = 0) (fun z => ?_)] at he
    swap
    · rw [responseCoord_add, responseCoord_shiftCoord]
      constructor
      · intro hz
        exact add_right_cancel (hz.trans (zero_add t).symm)
      · intro hz
        simp [hz]
    simpa only [sample, prEvent_map] using he
  have hs : (blsOrder : ℝ≥0∞) * Pr{let z ← sample}[z = 0] = 1 := by
    have h := tsum_prEvent_eq_one sample
    simp_rw [← hsame] at h
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card] using h
  have hne : (blsOrder : ℝ≥0∞) ≠ 0 := by norm_num [blsOrder]
  have ht : (blsOrder : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    Pr{let z ← $ᵗ (Masks BLSScalar U N)}[responseCoord z i = 0] =
        Pr{let z ← sample}[z = 0] := by simp only [sample, prEvent_map]
    _ = (blsOrder : ℝ≥0∞)⁻¹ := by
      calc
        _ = (blsOrder : ℝ≥0∞)⁻¹ * ((blsOrder : ℝ≥0∞) * Pr{let z ← sample}[z = 0]) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne ht, one_mul]
        _ = _ := by rw [hs, mul_one]
    _ ≤ _ := le_rfl

private theorem responseCoord_respond_zero (r : Nonzero BLSScalar × Nonzero BLSScalar)
    (c : BLSScalar) (i : ResponseIndex U N) :
    Pr{let z ← $ᵗ (Masks BLSScalar U N)}[responseCoord (respond w r c z) i = 0] ≤
      (blsOrder : ℝ≥0∞)⁻¹ := by
  let e := Equiv.addRight (respond w r c 0)
  have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).prEvent_eq
    (fun z => responseCoord z i = 0)
  rw [prEvent_map] at he
  have ht (z : Masks BLSScalar U N) : e z = respond w r c z := by
    change z + respond w r c 0 = respond w r c z
    simp [respond]
  rw [prEvent_congr _ _ (fun z => responseCoord (respond w r c z) i = 0)
    (fun z => by rw [ht])] at he
  exact he.le.trans (responseCoord_uniform_zero i)

omit [SampleableType Device] [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT] in
/-- A nonzero challenge can only abort if one of the actual response scalars
is zero. All these scalars are translates of individual uniform masks. -/
theorem bbsResponse_zero_le (x : BLSScalar) (h : Related v x w) (commit : ∀ j, v.commitments j ≠ 0)
    (r : Nonzero BLSScalar × Nonzero BLSScalar) {c : BLSScalar} (hc : c ≠ 0) :
    Pr{let mask ← $ᵗ (Masks BLSScalar U N)}[¬ ValidResponse v (first v w r mask) c (respond w r c mask)] ≤
      bbsResponseZeroLoss U N := by
  classical
  refine (prEvent_mono _ _
    (fun mask => ∃ j ∈ (Finset.univ : Finset (ResponseIndex U N)), responseCoord (respond w r c mask) j = 0)
    (fun mask hbad => ?_)).trans ?_
  · by_contra hn
    have hAll (i : ResponseIndex U N) : responseCoord (respond w r c mask) i ≠ 0 :=
      fun hi => hn ⟨i, Finset.mem_univ _, hi⟩
    have hA : (first v w r mask).Abar ≠ 0 := smul_ne_zero (mul_ne_zero r.1.property r.2.property) h.A_nonzero
    have hB := congrArg Announcements.Bbar (recoverFirst_respond v w x h r c mask)
    change x • (first v w r mask).Abar = (first v w r mask).Bbar at hB
    have hD : (first v w r mask).D ≠ 0 := smul_ne_zero r.2.property h.signed_nonzero
    exact hbad ⟨hA, hB ▸ smul_ne_zero h.x_nonzero hA, hD, commit, hc,
      hAll (.inl 0), hAll (.inl 1), hAll (.inl 2), fun j => hAll (.inr (.inl j)), fun j => hAll (.inr (.inr j))⟩
  · refine (prEvent_exists_finset_le_card_mul _ _ _ (fun j _ => responseCoord_respond_zero w r c j)).trans_eq ?_
    simp [Fintype.card_sum, bbsResponseZeroLoss, div_eq_mul_inv, add_assoc]

private def randomizerFromIndex (i : Fin (blsOrder - 1)) : Nonzero BLSScalar := by
  have hi : i.val + 1 < blsOrder := by have := i.isLt; omega
  refine ⟨(i.val + 1 : Nat), fun h => ?_⟩
  have he := ZMod.val_natCast_of_lt hi
  rw [h, ZMod.val_zero] at he
  omega

private instance : NeZero (blsOrder - 1) := ⟨by decide⟩

/-- Add all independent uniform response masks to the supplied nonzero randomizers. -/
noncomputable def bbsCoinsFromRandomizers (U N : Nat)
    (randomizers : ProbComp (Nonzero BLSScalar × Nonzero BLSScalar)) : ProbComp (BbsCoins U N) := do
  let r ← randomizers
  let mask ← $ᵗ (Masks BLSScalar U N)
  pure (r, mask)

/-- Sample two independent uniform nonzero randomizers and all independent
uniform response masks. The randomizer indices enumerate the nonzero field. -/
noncomputable def uniformBbsCoins (U N : Nat) : ProbComp (BbsCoins U N) :=
  bbsCoinsFromRandomizers U N ((fun r => (randomizerFromIndex r.1, randomizerFromIndex r.2)) <$>
    ($ᵗ (Fin (blsOrder - 1) × Fin (blsOrder - 1))))

set_option maxHeartbeats 1500000 in
/-- On a cache fresh at this stage's possible slot-0 addresses, the returned
proof can be absent only because of a zero reduced challenge or a zero in
its full response vector. The whole raw answer and cache update are retained. -/
theorem bbsFromSampler_fresh_abort_le_of_randomizers (x : BLSScalar) (h : Related v x w)
    (commit : ∀ j, v.commitments j ≠ 0) (cache : Cache Key (FieldWord × Device))
    (fresh : ∀ coins, cache (bbsAttemptKey req v w builder coins) = none)
    (randomizers : ProbComp (Nonzero BLSScalar × Nonzero BLSScalar)) :
    Pr{let z ← (bbsFromSampler req v w builder (bbsCoinsFromRandomizers U N randomizers)).run cache}[z.1 = none] ≤
      bbsChallengeZeroLoss + bbsResponseZeroLoss U N := by
  classical
  let finish (coins : BbsCoins U N) (answer : FieldWord × Device) :=
    bbsFinish req v w builder coins answer.1
  let put (coins : BbsCoins U N) (answer : FieldWord × Device) :=
    (finish coins answer, Function.update cache (bbsAttemptKey req v w builder coins) (some answer))
  let sample := bbsCoinsFromRandomizers U N randomizers
  have hRun : (bbsFromSampler req v w builder sample).run cache =
      (sample >>= fun coins => ($ᵗ (FieldWord × Device)) >>= fun answer => pure (put coins answer)) := by
    simp only [bbsFromSampler, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine bind_congr fun coins => ?_
    simp only [bbsAttemptFromCoins, StateT.run_bind, StateT.run_pure]
    rw [roStep_run_fresh _ _ (fresh coins), bind_map_left]
  rw [hRun, (EvalDistEq.bind_bind_swap sample ($ᵗ (FieldWord × Device)) (fun coins answer => pure (put coins answer))).prEvent_eq]
  let freshDraw := ($ᵗ (FieldWord × Device)) >>= fun answer =>
    sample >>= fun coins => pure (coins, answer)
  have hForget :
      Pr{let z ← ($ᵗ (FieldWord × Device)) >>= fun answer => sample >>= fun coins => pure (put coins answer)}[z.1 = none] =
        Pr{let z ← freshDraw}[finish z.1 z.2 = none] := by
    apply prEvent_bind_congr
    intro answer
    apply prEvent_bind_congr
    intro coins
    rfl
  rw [hForget]
  refine (prEvent_le_prEvent_add_prEvent_and_not freshDraw (fun z => finish z.1 z.2 = none)
    (fun z => scalarAnswer z.2.1 = 0)).trans (add_le_add ?_ ?_)
  · have he : Pr{let z ← freshDraw}[scalarAnswer z.2.1 = 0] =
        Pr{let word ← $ᵗ (FieldWord × Device)}[scalarAnswer word.1 = 0] := by
      refine (prEvent_bind_congr _ _ (fun answer => (pure answer : ProbComp _)) _
        (fun answer => scalarAnswer answer.1 = 0) (fun answer => ?_)).trans ?_
      · have assign : (sample >>= fun coins => pure (coins, answer)) = (·, answer) <$> sample := by
          simp only [map_eq_bind_pure_comp, Function.comp_def]
        rw [assign, prEvent_map]
        by_cases hWord : scalarAnswer answer.1 = 0 <;> simp [hWord]
      · rw [bind_pure]
    rw [he, SampleableType.prEvent_uniformSample_fst (β := Device) (fun word : FieldWord => scalarAnswer word = 0)]
    exact bbsChallenge_zero_le
  · unfold freshDraw
    refine prEvent_bind_le_of_forall_le _ _ _ (fun answer => ?_)
    by_cases hWord : scalarAnswer answer.1 = 0
    · simp [hWord]
    · unfold sample bbsCoinsFromRandomizers
      simp only [bind_assoc, pure_bind]
      refine prEvent_bind_le_of_forall_le _ _ _ (fun r => ?_)
      let pack (mask : Masks BLSScalar U N) := ((r, mask), answer)
      have assign : (($ᵗ (Masks BLSScalar U N)) >>= fun mask => pure (pack mask)) =
          pack <$> ($ᵗ (Masks BLSScalar U N)) := by simp only [map_eq_bind_pure_comp, Function.comp_def]
      change Pr{let z ← ($ᵗ (Masks BLSScalar U N)) >>= fun mask => pure (pack mask)}[finish z.1 z.2 = none ∧
        ¬ scalarAnswer z.2.1 = 0] ≤ _
      rw [assign, prEvent_map]
      refine (prEvent_mono _ _
        (fun mask => ¬ ValidResponse v (first v w r mask)
          (scalarAnswer answer.1) (respond w r (scalarAnswer answer.1) mask))
        (fun mask hbad hValid => ?_)).trans ?_
      · simpa [finish, bbsFinish, pack, hValid] using hbad.1
      · exact bbsResponse_zero_le v w x h commit _ hWord

/-- The guarded first attempt with independently sampled nonzero randomizers. -/
theorem bbsFromSampler_fresh_abort_le (x : BLSScalar) (h : Related v x w)
    (commit : ∀ j, v.commitments j ≠ 0) (cache : Cache Key (FieldWord × Device))
    (fresh : ∀ coins, cache (bbsAttemptKey req v w builder coins) = none) :
    Pr{let z ← (bbsFromSampler req v w builder (uniformBbsCoins U N)).run cache}[z.1 = none] ≤
      bbsChallengeZeroLoss + bbsResponseZeroLoss U N :=
  bbsFromSampler_fresh_abort_le_of_randomizers req v w builder x h commit cache fresh _

/-- The first-stage abort bound when the wallet starts BBS on the empty table. -/
theorem bbsFromSampler_empty_abort_le (x : BLSScalar) (h : Related v x w)
    (commit : ∀ j, v.commitments j ≠ 0) :
    Pr{let z ← (bbsFromSampler (Device := Device) req v w builder (uniformBbsCoins U N)).run (fun _ => none)}[z.1 = none] ≤
      bbsChallengeZeroLoss + bbsResponseZeroLoss U N :=
  bbsFromSampler_fresh_abort_le req v w builder x h commit _ (fun _ => rfl)

end DeviceBinding.AcceptedTranscript.G2

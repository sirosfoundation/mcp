-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TransferPrivacy
import Socket.Proofs.Priv.Stat

/-! # Honest transfer failure under arbitrary in-range replies

An integer mask in the common interior of the response interval succeeds for
all challenges. The bad-mask events are therefore measured on the prover's
private preparation draws, even when the replies depend on its first messages.
-/

namespace DeviceBinding

open OracleComp OracleSpec ENNReal

private instance (cfg : TransferConfig) : NeZero cfg.upper := ⟨pow_ne_zero _ (by decide)⟩

/-- The conservative per-entry loss from the two ends of the mask interval. -/
noncomputable def transferMaskLoss (cfg : TransferConfig) : ℝ≥0∞ :=
  2 * ((cfg.lower : ℝ≥0∞) / cfg.upper)

/-- This interval is valid simultaneously for every in-range challenge. -/
theorem transferMask_interval {cfg : TransferConfig} {m c k : Nat}
    (hm : m < 2 ^ cfg.bx) (hc : c < cfg.challengeBound)
    (hlo : cfg.lower ≤ k) (hhi : k + cfg.lower ≤ cfg.upper) :
    cfg.lower ≤ k + c * m ∧ k + c * m < cfg.upper := by
  have hshift : c * m < cfg.lower := by
    simpa only [TransferConfig.lower, TransferConfig.challengeBound, pow_add, mul_comm] using
      Nat.mul_lt_mul_of_lt_of_lt hc hm
  omega

private theorem uniformMask_lower (cfg : TransferConfig) :
    Pr{let k ← $ᵗ Fin cfg.upper}[k.val < cfg.lower] = (cfg.lower : ℝ≥0∞) / cfg.upper := by
  classical
  have hle : cfg.lower ≤ cfg.upper := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  let small : Finset (Fin cfg.upper) := Finset.univ.filter fun k => k.val < cfg.lower
  let equiv : ↥small ≃ Fin cfg.lower :=
    ⟨fun k => ⟨k.val.val, (Finset.mem_filter.mp k.property).2⟩,
     fun k => ⟨⟨k.val, k.isLt.trans_le hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩,
     fun _ => rfl, fun _ => rfl⟩
  have he := Fintype.card_congr equiv
  rw [Fintype.card_coe, Fintype.card_fin] at he
  change (small.card : ℝ≥0∞) / cfg.upper = _
  rw [he]

private theorem uniformMask_outside_le (cfg : TransferConfig) :
    Pr{let k ← $ᵗ Fin cfg.upper}[¬ (cfg.lower ≤ k.val ∧ k.val + cfg.lower ≤ cfg.upper)] ≤
      transferMaskLoss cfg := by
  have hhigh := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Fin.revPerm (n := cfg.upper)).bijective).prEvent_eq (fun k => k.val < cfg.lower)
  rw [prEvent_map] at hhigh
  refine (prEvent_mono _ _ (fun k : Fin cfg.upper => k.val < cfg.lower ∨ k.rev.val < cfg.lower)
    (fun k hk => ?_)).trans ((prEvent_or_le _ _ _).trans ?_)
  · rw [Fin.val_rev]
    have := k.isLt
    omega
  · change Pr{let k ← $ᵗ Fin cfg.upper}[k.val < cfg.lower] +
      Pr{let k ← $ᵗ Fin cfg.upper}[(Fin.revPerm k).val < cfg.lower] ≤ _
    rw [hhigh, uniformMask_lower, transferMaskLoss, two_mul]

/-- A set that passes for every vector of in-range transfer challenges. -/
def transferSetTotal {G1 Tom Chal : Type} (ready : List (TransferPrepared G1 Tom Chal)) : Prop :=
  ∀ p ∈ ready, ∀ c, (p.2 c).isSome

theorem transferSetTotal_replies {G1 Tom Chal : Type} {ready : List (TransferPrepared G1 Tom Chal)}
    (h : transferSetTotal ready) (c : Chal) :
    ((ready.map (finalizeTransferEntry c)).mapM Prod.snd).isSome := by
  induction ready with
  | nil => simp
  | cons p tail ih =>
    have hp := h p (List.mem_cons_self ..) c
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases h₁ : p.2 c with
    | none => simp [h₁] at hp
    | some ans =>
      cases h₂ : (tail.map (finalizeTransferEntry c)).mapM Prod.snd with
      | none => simp [h₂] at ht
      | some answers => simp [List.mapM_cons, finalizeTransferEntry, h₁, h₂]

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

/-- The exact prepared responder fails for some challenge only if its integer
mask falls outside the common interval. -/
theorem prepareTransferEntry_not_total_le (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    {m : Nat} (hm : m < 2 ^ cfg.bx) (s : BLSScalar) (rho : TomScalar) :
    Pr{let p ← prepareTransferEntry cfg Y0 Y1 GT HT m s rho}[¬ ∀ c, (p.2 c).isSome] ≤
      transferMaskLoss cfg := by
  unfold prepareTransferEntry
  rw [prEvent_map]
  refine (prEvent_mono _ _ (fun r : TransferMasks cfg =>
    ¬ (cfg.lower ≤ r.1.val ∧ r.1.val + cfg.lower ≤ cfg.upper)) (fun r hbad hgood => ?_)).trans ?_
  · apply hbad
    intro c
    have hr := transferMask_interval hm c.isLt hgood.1 hgood.2
    change (if cfg.lower ≤ r.1.val + c.val * m ∧ r.1.val + c.val * m < cfg.upper then
      some _ else (none : Option TransferPayload)).isSome
    simp [hr]
  · rw [SampleableType.prEvent_uniformSample_fst (β := BLSScalar × TomScalar)
      (fun k : Fin cfg.upper => ¬ (cfg.lower ≤ k.val ∧ k.val + cfg.lower ≤ cfg.upper))]
    exact uniformMask_outside_le cfg

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem prEvent_mapM_exists_le {A B : Type} (draw : A → ProbComp B) (bad : B → Prop)
    (ε : ℝ≥0∞) (h : ∀ a, Pr{let x ← draw a}[bad x] ≤ ε) (xs : List A) :
    Pr{let ys ← xs.mapM draw}[∃ y ∈ ys, bad y] ≤ xs.length * ε := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.mapM_cons, show (do let b ← draw a; let ys ← xs.mapM draw; pure (b :: ys)) =
      (draw a >>= fun b => (b :: ·) <$> xs.mapM draw) from by simp [map_eq_bind_pure_comp]]
    rw [prEvent_bind_eq_tsum, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm _ ε]
    calc
      _ ≤ ∑' b, Pr{let x ← draw a}[x = b] *
          ((if bad b then 1 else 0) + Pr{let ys ← xs.mapM draw}[∃ y ∈ ys, bad y]) := by
        apply tsum_le_tsum
        intro b
        refine mul_le_mul' le_rfl ?_
        rw [prEvent_map]
        by_cases hb : bad b
        · simp only [hb, ite_true]
          exact (prEvent_le_one _).trans le_self_add
        · simp only [hb, ite_false, zero_add]
          exact (prEvent_congr _ _ _ (fun ys => by simp [hb])).le
      _ = Pr{let x ← draw a}[bad x] + Pr{let ys ← xs.mapM draw}[∃ y ∈ ys, bad y] := by
        simp_rw [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul,
          prEvent_eq_tsum_ite (draw a) bad]
        congr 1
        exact tsum_congr fun b => by by_cases hb : bad b <;> simp [hb]
      _ ≤ _ := add_le_add (h a) ih

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem prEvent_mapM_replicate_all_le {B : Type} (draw : ProbComp B) (bad : B → Prop)
    (ε : ℝ≥0∞) (h : Pr{let x ← draw}[bad x] ≤ ε) (n : Nat) :
    Pr{let ys ← (List.replicate n ()).mapM (fun _ => draw)}[∀ y ∈ ys, bad y] ≤ ε ^ n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.mapM_cons, show
      (do let b ← draw; let ys ← (List.replicate n ()).mapM (fun _ => draw); pure (b :: ys)) =
        (draw >>= fun b => (b :: ·) <$> (List.replicate n ()).mapM (fun _ => draw)) from
          by simp [map_eq_bind_pure_comp], prEvent_bind_eq_tsum]
    calc
      _ = Pr{let x ← draw}[bad x] *
          Pr{let ys ← (List.replicate n ()).mapM (fun _ => draw)}[∀ y ∈ ys, bad y] := by
        rw [prEvent_eq_tsum_ite draw bad, ← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro b
        rw [prEvent_map]
        by_cases hb : bad b
        · simp only [hb, ite_true]
          congr 1
          exact prEvent_congr _ _ _ (fun ys => by simp [hb])
        · simp [hb]
      _ ≤ ε ^ (n + 1) := by simpa only [pow_succ'] using mul_le_mul' h ih

/-- Independently sampled sets all lack a guaranteed reply with probability at
most the power of the per-set union bound. The set count includes the initial
attempt, so zero sets gives the bound one. -/
theorem prepareTransferSets_not_total_le {entries : Nat} (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (m : Fin entries → Nat) (hm : ∀ j, m j < 2 ^ cfg.bx)
    (s : Fin entries → BLSScalar) (rho : Fin entries → TomScalar) (n : Nat) :
    Pr{let sets ← prepareTransferSets (fun j => prepareTransferEntry cfg Y0 Y1 GT HT (m j) (s j) (rho j)) n}[∀ ready ∈ sets, ¬ transferSetTotal ready] ≤ ((entries : ℝ≥0∞) * transferMaskLoss cfg) ^ n := by
  apply prEvent_mapM_replicate_all_le
  unfold prepareTransferSet
  refine (prEvent_mono _ _ (fun ready => ∃ p ∈ ready, ¬ ∀ c, (p.2 c).isSome) (fun ready h => ?_)).trans ?_
  · simpa only [transferSetTotal, not_forall, not_imp, exists_prop] using h
  · refine (prEvent_mapM_exists_le _ _ (transferMaskLoss cfg) (fun j => ?_) (List.finRange entries)).trans_eq ?_
    · rw [prEvent_map]
      exact (prEvent_mono _ _ (fun p : TransferPrepared G1 Tom (Fin cfg.challengeBound) =>
        ¬ ∀ c, (p.2 c).isSome) (fun p h htotal => h (fun c => htotal (c j)))).trans
        (prepareTransferEntry_not_total_le cfg Y0 Y1 GT HT (hm j) (s j) (rho j))
    · rw [List.length_finRange]

end DeviceBinding

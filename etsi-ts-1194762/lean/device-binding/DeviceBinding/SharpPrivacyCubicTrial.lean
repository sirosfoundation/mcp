-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyCubic
import DeviceBinding.SharpPrivacyIssuePrior

/-! The sharper bound for the actual one-call raw issuer. Compare
either to a public simulator or to a second admissible input at the
same issuer. Only the presentation-side marginal is compared. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Policy Trial Entry Table Result Setup Admissible)

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h v : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

variable (prior : PluginNonce → Finset Address)

noncomputable def cubicAllowance : ℝ≥0∞ :=
  average nonce (fun n => ((prior n).card : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3)

theorem cubicAllowance_le {k : ℕ} (size : ∀ n ∈ support nonce, (prior n).card ≤ k) :
    cubicAllowance nonce prior ≤ (k : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3 := by
  apply average_le
  intro n hn
  exact ENNReal.div_le_div_right (by exact_mod_cast size n hn) _

variable [DecidableEq Address]

local notation "View" => view (Raw := Raw) p d hash x
local notation "Real" => Honest.trial p d hash cyclic x policy m pk h nonce start

private theorem compare_branches (setup : Setup p x)
    (ok : Admissible p d policy m pk h v)
    (other : BLSScalar → ProbComp PublicTrial)
    (stop : ∀ e, x + e = 0 → other e = pure (refusal start))
    (go : ∀ e, x + e ≠ 0 → ∃ next, other e = joined nonce next ∧
      ∀ n ∈ support nonce, ∀ w, Honest.Ready p d w x →
        tv (observed p d n hash cyclic w x start) (next n) ≤
          ((prior n).card : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3) :
    tv (View <$> Real) (($ᵗ BLSScalar) >>= other) ≤ cubicAllowance nonce prior := by
  rw [trial_eq,map_bind]
  refine (weighted _ _ _ _ (fun _ => cubicAllowance nonce prior) ?_).trans ?_
  · intro e _
    have E := refusal_iff p d x policy m pk h v setup ok e
    unfold attempt
    cases hs : Honest.issue p x policy m pk e with
    | none =>
      rw [stop e (E.mp hs),map_pure]
      exact (same _).trans_le zero_le
    | some a =>
      have ready := (Honest.ready_of_issue p d x policy m pk h v setup ok e hs).2
      have nz : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (E.mpr u))
      obtain ⟨next,hnext,close⟩ := go e nz
      rw [hnext,after_eq]
      refine (weighted nonce nonce _ _ (fun n =>
        ((prior n).card : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3) ?_).trans ?_
      · intro n hn
        exact (Independent.distance_map (released n) _ _).trans (close n hn _ ready)
      · rw [same,zero_add]
        exact le_rfl
  · rw [same,zero_add]
    exact average_le _ _ (fun _ _ => le_rfl)

theorem cubic_public (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (cover : Covered p d hash nonce start prior) :
    tv (View <$> Real) (publicAfter p d hash cyclic nonce start) ≤
      cubicAllowance nonce prior := by
  let : MeasurableSpace PublicTrial := ⊤
  let next := fun n => priorFull p d n hash cyclic start
  have shift := PS.uniform_bind (Equiv.addLeft x) (onCoin nonce start next)
  refine Eq.trans_le (measureETVDist_congr EvalDistEq.rfl shift.symm) ?_
  refine compare_branches p d hash cyclic x policy m pk h v nonce start prior
    setup ok _ (fun e he => ite_eq_left he) ?_
  intro e he
  exact ⟨next,ite_eq_right he,fun n hn w ready =>
    cubic_prior p d n hash cyclic w start x ready (cover n hn)⟩

theorem cubic_compare (m' : Raw) (pk' : BlsG1) (h' v' : BLSScalar)
    (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (ok' : Admissible p d policy m' pk' h' v') (cover : Covered p d hash nonce start prior) :
    tv (View <$> Real)
      (View <$> Honest.trial p d hash cyclic x policy m' pk' h' nonce start) ≤
        cubicAllowance nonce prior := by
  rw [trial_eq p d hash cyclic x policy m' pk' h' nonce start]
  have E := refusal_iff p d x policy m' pk' h' v' setup ok'
  rw [map_bind]
  refine compare_branches p d hash cyclic x policy m pk h v nonce start prior setup ok _ ?_ ?_
  · intro e he
    rw [attempt,(E e).mpr he,map_pure]
    rfl
  · intro e he
    have nonempty : Honest.issue p x policy m' pk' e ≠ none := mt (E e).mp he
    obtain ⟨b,signed⟩ := Option.ne_none_iff_exists'.mp nonempty
    rw [attempt,signed]
    have right := (Honest.ready_of_issue p d x policy m' pk' h' v' setup ok' e signed).2
    exact ⟨_,after_eq p d hash cyclic x h' nonce start b,fun n hn w left =>
      cubic_two p d n hash cyclic w start x _ left right (cover n hn)⟩

end DeviceBinding.SharpDate.Privacy

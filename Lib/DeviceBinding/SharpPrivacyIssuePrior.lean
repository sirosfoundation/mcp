-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyIssue

/-! Average the single-use contact bound over the genuine signing
attempt and nonce. The coverage requirement can vary with the nonce.
Refusal is retained by both experiments and pays no contact cost. -/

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

def Covered : Prop := ∀ n ∈ support nonce, Covers p d n hash start (prior n)

noncomputable def allowance : ℝ≥0∞ :=
  average nonce (fun n => ((prior n).card : ℝ≥0∞) / blsOrder)

noncomputable def chargeAt (e : BLSScalar) : ℝ≥0∞ :=
  if x + e = 0 then 0 else allowance nonce prior

theorem allowance_le {k : ℕ} (size : ∀ n ∈ support nonce, (prior n).card ≤ k) :
    allowance nonce prior ≤ (k : ℝ≥0∞) / blsOrder := by
  apply average_le
  intro n hn
  exact ENNReal.div_le_div_right (by exact_mod_cast size n hn) _

private theorem joined_le (f g : PluginNonce → ProbComp Full)
    (bound : ∀ n ∈ support nonce, tv (f n) (g n) ≤ ((prior n).card : ℝ≥0∞) / blsOrder) :
    tv (joined nonce f) (joined nonce g) ≤ allowance nonce prior := by
  refine (weighted nonce nonce _ _ (fun n => ((prior n).card : ℝ≥0∞) / blsOrder) ?_).trans ?_
  · intro n hn
    exact (Independent.distance_map (released n) (f n) (g n)).trans (bound n hn)
  · rw [same,zero_add]
    exact le_rfl

private theorem coins_le (f g : BLSScalar → ProbComp PublicTrial)
    (bound : ∀ e, tv (f e) (g e) ≤ chargeAt x nonce prior e) :
    tv (($ᵗ BLSScalar) >>= f) (($ᵗ BLSScalar) >>= g) ≤ allowance nonce prior := by
  refine (weighted _ _ _ _ (chargeAt x nonce prior) (fun e _ => bound e)).trans ?_
  rw [same,zero_add]
  apply average_le
  intro e _
  unfold chargeAt
  split
  · exact zero_le
  · exact le_rfl

variable [DecidableEq Address]

local notation "Sim" => (fun n => priorFull p d n hash cyclic start)
local notation "Step" => attempt p d hash cyclic x policy m pk h nonce start
local notation "View" => view (Raw := Raw) p d hash x
local notation "Real" => Honest.trial p d hash cyclic x policy m pk h nonce start

noncomputable def publicAfter : ProbComp PublicTrial :=
  ($ᵗ BLSScalar) >>= onCoin nonce start Sim

theorem after_coin (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (cover : Covered p d hash nonce start prior) (e : BLSScalar) :
    tv (View <$> Step e) (onCoin nonce start Sim (x + e)) ≤ chargeAt x nonce prior e := by
  have E := refusal_iff p d x policy m pk h v setup ok e
  unfold attempt onCoin chargeAt
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    rw [ite_eq_left (E.mp hs),ite_eq_left (E.mp hs),map_pure]
    exact (same _).le
  | some a =>
    have ready := (Honest.ready_of_issue p d x policy m pk h v setup ok e hs).2
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (E.mpr u))
    rw [ite_eq_right H,ite_eq_right H,after_eq]
    exact joined_le nonce prior _ _ fun n hn =>
      prior_full p d n hash cyclic _ x start ready (cover n hn)

theorem public_after (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (cover : Covered p d hash nonce start prior) :
    tv (View <$> Real) (publicAfter p d hash cyclic nonce start) ≤ allowance nonce prior := by
  let : MeasurableSpace PublicTrial := ⊤
  rw [trial_eq,map_bind]
  have shift := PS.uniform_bind (Equiv.addLeft x) (onCoin nonce start Sim)
  refine Eq.trans_le (measureETVDist_congr EvalDistEq.rfl shift.symm) ?_
  exact coins_le x nonce prior _ _ (after_coin p d hash cyclic x policy m pk h v nonce
    start prior setup ok cover)

theorem compare_after (m' : Raw) (pk' : BlsG1) (h' v' : BLSScalar)
    (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (ok' : Admissible p d policy m' pk' h' v') (cover : Covered p d hash nonce start prior) :
    tv (View <$> Real)
      (View <$> Honest.trial p d hash cyclic x policy m' pk' h' nonce start) ≤
        allowance nonce prior := by
  rw [trial_eq,trial_eq,map_bind,map_bind]
  apply coins_le x nonce prior
  intro e
  have E := refusal_iff p d x policy m pk h v setup ok e
  have E' := refusal_iff p d x policy m' pk' h' v' setup ok' e
  unfold attempt chargeAt
  split
  next denied =>
    have H := E.mp denied
    rw [ite_eq_left H,E'.mpr H]
    exact (same _).le
  next a signed =>
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (signed.symm.trans (E.mpr u))
    have R : Honest.issue p x policy m' pk' e ≠ none := mt E'.mp H
    obtain ⟨b,signed'⟩ := Option.ne_none_iff_exists'.mp R
    rw [signed',ite_eq_right H,after_eq,after_eq]
    have left := (Honest.ready_of_issue p d x policy m pk h v setup ok e signed).2
    have right := (Honest.ready_of_issue p d x policy m' pk' h' v' setup ok' e signed').2
    exact joined_le nonce prior _ _ fun n hn =>
      prior_full_two p d n hash cyclic _ x start _ left right (cover n hn)

end DeviceBinding.SharpDate.Privacy

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyKey
import DeviceBinding.SharpPrivacyReceipt

/-! Retain just the issuer's signing draw e with the public presentation.
For the one-call signer, the log supplies e on success. Under raw
coverage a refusal identifies e uniquely. The simulator tests refusal
with the public issuer point. No holder point or tag is exported. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Policy Trial Entry Table Result Setup Admissible)

namespace Coin

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h v : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

variable (prior : PluginNonce → Finset Address)

def read (z : Trial Raw) : BLSScalar :=
  match z.log with
  | [] => -x
  | a :: _ => a.reply.2

theorem public_test (setup : Setup p x) (e : BLSScalar) :
    p.issuer + e • p.issuerBase = 0 ↔ x + e = 0 := by
  rw [setup.key,← add_smul]
  exact ⟨fun h => Classical.byContradiction fun ne => smul_ne_zero ne setup.issuerBase h,
    fun h => by rw [h,zero_smul]⟩

variable [DecidableEq Address]

local notation "Step" => attempt p d hash cyclic x policy m pk h nonce start
local notation "View" => view (Raw := Raw) p d hash x

/-- This projection returns exactly the coin drawn in the issuance
attempt, including in the refusal branch with an empty log. -/
theorem at_attempt (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (e : BLSScalar) {z : Trial Raw} (hz : z ∈ support (Step e)) : read x z = e := by
  have E := log_at_coin p d hash cyclic x policy m pk h nonce start e hz
  unfold read
  rw [E]
  unfold receipt
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    have H := (refusal_iff p d x policy m pk h v setup ok e).mp hs
    exact neg_eq_of_add_eq_zero_right H
  | some a => exact (Honest.exact_entry p x policy m pk e hs).1

theorem retain_coin (setup : Setup p x) (ok : Admissible p d policy m pk h v) :
    (fun z => (read x z,View z)) <$> Honest.trial p d hash cyclic x policy m pk h nonce start =
    (($ᵗ BLSScalar) >>= fun e => Prod.mk e <$> (View <$> Step e)) := by
  rw [trial_eq,map_bind]
  refine bind_congr fun e => ?_
  rw [Functor.map_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro z hz
  have E := at_attempt p d hash cyclic x policy m pk h v nonce start setup ok e hz
  simp only [Function.comp_apply,E]

noncomputable def simulate (e : BLSScalar) : ProbComp PublicTrial :=
  if p.issuer + e • p.issuerBase = 0 then pure (refusal start)
  else joined nonce (fun n => priorFull p d n hash cyclic start)

omit [DecidableEq Address] in
private theorem join_bound (f g : PluginNonce → ProbComp Full)
    (h : ∀ n ∈ support nonce, tv (f n) (g n) ≤
      ((prior n).card : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3) :
    tv (joined nonce f) (joined nonce g) ≤ cubicAllowance nonce prior := by
  refine (weighted nonce nonce _ _ (fun n =>
    ((prior n).card : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3) ?_).trans ?_
  · intro n hn
    exact (Independent.distance_map (released n) _ _).trans (h n hn)
  · rw [same,zero_add]
    exact le_rfl

theorem simulate_one (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (cover : Covered p d hash nonce start prior) (e : BLSScalar) :
    tv (View <$> Step e) (simulate p d hash cyclic nonce start e) ≤
      cubicAllowance nonce prior := by
  have E := refusal_iff p d x policy m pk h v setup ok e
  unfold attempt simulate
  simp only [public_test p x setup e]
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    rw [ite_eq_left (E.mp hs),map_pure]
    exact (same _).trans_le zero_le
  | some a =>
    have ready := (Honest.ready_of_issue p d x policy m pk h v setup ok e hs).2
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (E.mpr u))
    rw [ite_eq_right H,after_eq]
    exact join_bound nonce prior _ _ fun n hn =>
      cubic_prior p d n hash cyclic _ start x ready (cover n hn)

theorem compare_one (m' : Raw) (pk' : BlsG1) (h' v' : BLSScalar)
    (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (ok' : Admissible p d policy m' pk' h' v') (cover : Covered p d hash nonce start prior)
    (e : BLSScalar) :
    tv (View <$> Step e)
      (View <$> attempt p d hash cyclic x policy m' pk' h' nonce start e) ≤
        cubicAllowance nonce prior := by
  have E := refusal_iff p d x policy m pk h v setup ok e
  have E' := refusal_iff p d x policy m' pk' h' v' setup ok' e
  unfold attempt
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    rw [E'.mpr (E.mp hs)]
    exact (same _).trans_le zero_le
  | some a =>
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (E.mpr u))
    have R : Honest.issue p x policy m' pk' e ≠ none := mt E'.mp H
    obtain ⟨b,signed⟩ := Option.ne_none_iff_exists'.mp R
    rw [signed,after_eq,after_eq]
    have left := (Honest.ready_of_issue p d x policy m pk h v setup ok e hs).2
    have right := (Honest.ready_of_issue p d x policy m' pk' h' v' setup ok' e signed).2
    exact join_bound nonce prior _ _ fun n hn =>
      cubic_two p d n hash cyclic _ start x _ left right (cover n hn)

end Coin

end DeviceBinding.SharpDate.Privacy

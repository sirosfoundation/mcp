-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixGame

/-! Only the final prover is replayed. The entire prior service remains fixed. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
variable [DecidableEq (Address L N D)] {n : ℕ} {S T : Type}
    [SampleableType T] (a : Schedule L N D k n Raw S)
    (encode : T → PluginNonce)
    (P : Config L N D → S → T →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)
local notation "Ch" => channel p pm pol
local notation "ReadyRun" => execute p hash pm cyclic x pol a
local notation "J" => (game p pm pol a)
local notation "Stop" => (fun z : (Ch).End (Memory n S) =>
  afterClient p hash pm encode P q (Memory.publicState (Prod.fst z)) (Prod.fst (Prod.snd z)))
local notation "Pub" => publicShow p hash pm cyclic pol
local notation "Plan" => plan p pm pol a
local notation "I" => startGame p hash pm cyclic x pol a
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "RunT" => retained p hash pm cyclic x pol a encode P q
local notation "Orig" => original p hash pm cyclic x pol a encode P
local notation "Client" => reporter p hash pm cyclic pol a encode P q

theorem history (setup : Setup p x) {r} (mem : r ∈ support RunT) :
    r.1.1.2 = rows p pol r.1.1.1.2 ∧ MultiUser.Proven (sign p x pol) r.1.1.1.2 ∧
    ∀ z ∈ r.1.1.2, Logged p x pol z.raw z.input.1 z := by
  simp only [retained,Blocks.trial,mem_support_bind_iff,support_map] at mem
  obtain ⟨⟨st,σ,b,log⟩,h,n,_,z,_,rfl⟩ := mem
  exact (valid p hash pm cyclic x pol a setup h).2

theorem replay (setup : Setup p x) [Fintype T]
    (inj : Function.Injective encode)
    (bound : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q) :
    (Blocks.project <$> RunT =ᵈ Orig) ∧
    Pr{let r ← RunT}[Accepted p (encode r.1.2.1) hash pm x r.1.2.2.1 ∧
      ¬ Blocks.collected (Settings r.1.2.1) slots r.1.2.2.1 r.1.2.2.2] ≤
      ((space a) : ℝ≥0∞) / Fintype.card T +
        ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord ∧
    expRuns RunT ≤ (q : ℝ≥0∞) + 9 := by
  refine ⟨Blocks.prefix_law Keys I (P p) Settings slots q
    (fun t => hash_key p (encode t) hash pm)
      (fun st t => (isQueryBoundP_congr_pred fun u => by cases u <;> rfl).mp (bound st t)),?_,?_⟩
  · have h := Blocks.prefix_missing Keys I (P p) Settings slots q
      (fun t => hash_key p (encode t) hash pm)
      (fun st t => (isQueryBoundP_congr_pred fun u => by cases u <;> rfl).mp (bound st t)) (fun t => mult p (encode t) hash pm)
      charges (fun _ t => Accepted p (encode t) hash pm x)
      (fun _ t o h => ((decision p (encode t) hash pm x o).mp h).1)
      (fun i j y b r u eq => inj (one_nonce p hash pm _ _ y b r u eq)) (space a)
      (fun _ hz => (valid p hash pm cyclic x pol a setup hz).1)
    refine h.trans (le_of_eq ?_)
    unfold Blocks.fee
    have e : (↑(1 : ℕ) * (↑(q+4) + ↑(4 : ℕ)) : ℝ≥0∞) = q + 8 := by push_cast; ring
    rw [e]
  · exact (Blocks.prefix_cost Keys I (P p) Settings slots q
      (fun t => mult p (encode t) hash pm)).trans (le_of_eq (by push_cast; ring))


end DeviceBinding.SharpVec.WithPm.Mixed

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixTerms
import DeviceBinding.SharpMixBound

/-! Conditional one-pass keyed attribution with private per-slot holder generation and selective disclosure. A provider bound must cover this revised reporter. -/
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

local notation "Pay" => fee p hash pm cyclic x pol a
local notation "Risk" => risk p hash pm cyclic x pol a encode P q
local notation "Fails" => Miss p hash pm x encode
local notation "UnsupportedAt" => Unsupported p hash pm x encode

open Exposure (erase)
variable [Fintype T]
local notation "Cost" => bound p hash pm cyclic x pol a encode P q
theorem afterInterleaved (setup : Setup p x) (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode)
    (limited : ∀ st j, IsQueryBoundP (P p st j) (· matches .inr _) q) :
    (Blocks.project <$> RunT =ᵈ Orig) ∧
    (∀ z ∈ support Orig, z.1.2 = rows p pol z.1.1.2 ∧ MultiUser.Proven (sign p x pol) z.1.1.2 ∧
      ∀ r ∈ z.1.2, Logged p x pol r.raw r.input.1 r) ∧
    Pr{let z ← RunT}[Fails (erase z)] ≤ Cost ∧
    Pr{let z ← Orig}[UnsupportedAt (z.1.2,z.2)] ≤ Cost ∧
    Pr{let z ← Orig}[freshFinal encode z.1.1 z.2.1 z.2.2 ∧ UnsupportedAt (z.1.2,z.2)] ≤ Cost ∧
    IsQueryBoundP Client (fun u => u.isRight = true) (a.cap.issues + a.cap.corruptions) ∧
    before p hash pm cyclic x pol a ≤ maximum a ∧
    expRuns RunT ≤ (q : ℝ≥0∞) + 9 ∧
    (∀ st t j, expRuns (Blocks.attempts (Settings j) slots (Keys j) t (P p st j) q) ≤
      (q : ℝ≥0∞) + 9) := by
  obtain ⟨law,miss,none,cost⟩ :=
    attribution p hash pm cyclic x pol a encode P q setup seed inj limited
  have U := none.trans miss
  refine ⟨law,fun _ hz => separate p hash pm cyclic x pol a encode P setup hz,
    miss,U,?_,call_bound p hash pm cyclic pol a encode P q,
    (resources p hash pm cyclic x pol a setup).1,cost,terminal p hash pm encode P q⟩
  exact (prEvent_mono _ _ _ (fun _ h => h.2)).trans U

theorem ceiling (setup : Setup p x) :
    Cost ≤ ((space a) : ℝ≥0∞) / Fintype.card T +
      ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
        (Risk + ((a.cap.corruptions : ℝ≥0∞) / blsOrder + maximum a)) := by
  unfold bound fee
  rw [← mul_div_assoc,mul_one]
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (resources p hash pm cyclic x pol a setup).1))

end DeviceBinding.SharpVec.WithPm.Mixed

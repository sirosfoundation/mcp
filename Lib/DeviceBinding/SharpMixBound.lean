-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixSwitch
import DeviceBinding.SharpMixReplay

/-! Score the union of provider alternatives on the public client. The honest controller never exports the private vault. -/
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
noncomputable def bound :=
  ((space a) : ℝ≥0∞) / Fintype.card T +
    ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (Risk + Pay)

theorem attribution (setup : Setup p x) (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode)
    (limited : ∀ st j, IsQueryBoundP (P p st j) (· matches .inr _) q) :
    (Blocks.project <$> RunT =ᵈ Orig) ∧
    Pr{let r ← RunT}[Fails (erase r)] ≤ bound p hash pm cyclic x pol a encode P q ∧
    Pr{let z ← Orig}[UnsupportedAt (z.1.2,z.2)] ≤
      Pr{let r ← RunT}[Fails (erase r)] ∧
    expRuns RunT ≤ (q : ℝ≥0∞) + 9 := by
  obtain ⟨law,missing,cost⟩ := replay p hash pm cyclic x pol a encode P q setup inj limited
  refine ⟨law,?_,?_,cost⟩
  · have d := transfer p hash pm cyclic x pol a encode P q setup
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add missing d))
    intro r hr bad
    by_cases found : Blocks.collected (Settings r.1.2.1) slots r.1.2.2.1 r.1.2.2.2
    · refine .inr ((classify p _ hash pm x _ _ bad.1 found ?_).resolve_left bad.2)
      intro z mem
      have hist := history p hash pm cyclic x pol a encode P q setup hr
      obtain ⟨adm,encoded⟩ := row p x pol _ _ z (hist.2.2 z mem)
      rw [encoded]
      exact seed _ _ adm
    · exact .inl ⟨bad.1,found⟩
  · rw [← law.prEvent_eq,prEvent_map]
    exact prEvent_mono _ _ _ fun r => unsupported_miss p hash pm x encode (erase r)

end DeviceBinding.SharpVec.WithPm.Mixed

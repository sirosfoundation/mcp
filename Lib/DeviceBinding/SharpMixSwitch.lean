-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixMarginal

/-! The reference risk is scored on the actual successful log of the revised public client. The submission still includes all keyed alternatives. -/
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

noncomputable def risk :=
  Pr{let z ← Honest.Online.challenge p x pol (fun _ => Client)}[ProviderWin p hash pm x encode z]

theorem transfer (setup : Setup p x) :
    Pr{let r ← RunT}[ProviderWin p hash pm x encode (r.1.2,r.1.1.2)] ≤
      risk p hash pm cyclic x pol a encode P q + fee p hash pm cyclic x pol a := by
  let : MeasurableSpace ((T × Saved L N D k) × List (Honest.Input L)) := ⊤
  have H := comparison p hash pm cyclic x pol a encode P q setup
  have d := (prEvent_le_prEvent_add_measureETVDist
    (scored p hash pm cyclic x pol a encode P q) (sent p hash pm cyclic x pol a encode P q)
    (win p hash pm x encode pol) Measurable.of_discrete).trans
      (add_le_add le_rfl ((measureETVDist_comm _ _).trans_le H))
  rw [← project p hash pm cyclic x pol a encode P q,sent,prEvent_map,prEvent_map] at d
  simp only [win_iff] at d
  refine le_trans ?_ d
  exact prEvent_mono _ _ _ fun r h => ⟨r.1.1.2,rfl,h⟩

end DeviceBinding.SharpVec.WithPm.Mixed

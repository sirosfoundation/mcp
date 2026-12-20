-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowRounds

/-! # Charge the expected sum over one held credential

The mask refusal, both sequential cache snapshots and the verifier
decision are retained. The charge is evaluated at the real state after
the observer's reads and before the next presentation randomness. -/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT S : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (p : Parameters) (M : Record) (k : Key)
local notation "P" => DatePm.Ordered.ps p
local notation "K" => PS.publicKey p.bp₂ k
local notation "W" => PSDate.Config.issuedHolder (config p) base M k
local notation "Y" => visibleNym p M

noncomputable def fee (pk : VectorKey) : Option Nonce → PTable GT → ℝ≥0∞
  | none, _ => 0
  | some i, t => HonestShowGate.price p pk i t

noncomputable def idealCall (pub : Public) (shown : BLSScalar) (nym : BlsG1) (pk : VectorKey) :
    Call GT := served (auxiliary e base pub shown nym pk)

theorem one (u : BLSScalarˣ) (ready : (P).Ready M)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (i : Option Nonce) (t : PTable GT) (finite : ∃ n, CacheSize t n) :
    Session.tv (idealCall e base (published p) (M 0) Y K i t)
      (realCall e p (W u) i t) ≤ fee p K i t := by
  cases i with
  | none => simp only [idealCall,realCall,served,fee,Session.same,le_refl]
  | some i =>
    obtain ⟨n,h⟩ := finite
    let : MeasurableSpace (Snapshot GT) := ⊤
    have d := (measureETVDist_comm _ _).trans_le
      (HonestShowGate.single e base p M k i t ready gen n h u)
    exact (DateComparison.keep_cost _ _ (fun z : Snapshot GT => (some z.1,z.2))).trans d

theorem adaptive (u : BLSScalarˣ) (ready : (P).Ready M)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (a : List (Round GT S)) (s : S) (t : PTable GT) (n : ℕ) (size : CacheSize t n) :
    Session.tv (play (realCall e p (W u)) a s t)
      (play (idealCall e base (published p) (M 0) Y K) a s t) ≤
    Session.average (play (realCall e p (W u)) a s t) (Session.Held.ledger (fee p K)) := by
  let : MeasurableSpace (Calls GT S) := ⊤
  let real := realCall e p (W u)
  let sim := idealCall e base (published p) (M 0) Y K
  let steps := (a.map Round.install).map Session.Round.step
  have v : (right p (W u).key).Valid e (W u) := (fresh p M e base k u ready).2.2.1
  have path := Session.Held.finite_path real (fun _ t => ∃ n, CacheSize t n) 3
    (fun _ _ m h => ⟨m,h⟩) (growth e p (W u) v) (a.map Round.install) s t n size
  refine (measureETVDist_comm _ _).trans_le ((Session.adaptive sim real steps s t).trans ?_)
  exact (Session.charge_expected sim real (fee p K) _ (one e base p M k u ready gen)
    steps s t path).trans_eq (Session.Held.ledger_mean real steps s t (fee p K)).symm

end DeviceBinding.HonestShows

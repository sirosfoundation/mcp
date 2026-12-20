-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixReplay

/-! The pointwise continuation budget also covers states reached only in the public procedure. -/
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

local notation "Fails" => Miss p hash pm x encode
local notation "UnsupportedAt" => Unsupported p hash pm x encode

omit [SampleableType T] in
theorem terminal (st : S) (t : Exposure.Tbl L N D) (j : T) :
    expRuns (Blocks.attempts (Settings j) slots (Keys j) t (P p st j) q) ≤ (q : ℝ≥0∞) + 9 :=
  (Blocks.budget _ _ _ _ _ _ (mult p (encode j) hash pm)).trans
    (le_of_eq (by push_cast; ring))

def freshFinal (log : Audit L N D k n Raw) (j : T) (out : Out L N D k) :=
  ∀ row ∈ log.1, encode j ≠ row.1 ∧
    ∀ y, row.2.2 = some y → ∀ w, y.1 = some w → ∀ o, w.1.1 = some o → out.1 ≠ o.1

theorem separate (setup : Setup p x) {z} (hz : z ∈ support Orig) :
    z.1.2 = rows p pol z.1.1.2 ∧ MultiUser.Proven (sign p x pol) z.1.1.2 ∧
    ∀ r ∈ z.1.2, Logged p x pol r.raw r.input.1 r := by
  simp only [original,Blocks.original,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨st,σ,b,log⟩,h,j,_,v,_,rfl⟩ := hz
  exact (valid p hash pm cyclic x pol a setup h).2

end DeviceBinding.SharpVec.WithPm.Mixed

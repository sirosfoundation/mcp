-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyIssuerRow
import DeviceBinding.SharpPrivacyPublicInput
import DeviceBinding.SharpReplayIssuerRow
import DeviceBinding.SharpProfileAfterKey

/-! A public DATE lookup made at the sampled issuer point. Its word
can be drawn independently of installation. Its address and the
resulting cache still depend on the actual installed parameters.
The earlier read, issuer and registration remain visible on timeout. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

open Sampled Honest.Online
namespace IssuerRow
open Keyed Keyed.Live

open Profile.AfterKey

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
variable [DecidableEq Address]

local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => PairTest.second b
local notation "UnitDraw" => (pure () : ProbComp Unit)
local notation "Reg" => (fun _ : Unit => PairTest.registration b)
local notation "U" => Profile.Prefix.scope (Warm.rules hash)
local notation "K" => kernel b old

noncomputable def read (p : Parameters) : ProbComp (FieldWord × Table) :=
  (roStep (addr b hash old p)).run (fun _ => none)

def prepare (word : FieldWord) (p : Parameters) : FieldWord × Table :=
  (word,Row.initial b (fun _ => hash p) old word)

local notation "Prep" => prepare b hash old
local notation "Read" => read b hash old

theorem read_law (p : Parameters) :
    Read p =ᵈ (fun word => Prep word p) <$> ($ᵗ FieldWord) := by
  rw [read,addr,Warm.fresh]
  exact EvalDistEq.rfl

noncomputable def real (i : Inputs ℕ) :
    ProbComp (Data (BLSScalar × Published) ℕ FieldWord) := do
  let word ← $ᵗ FieldWord
  retain Prep word <$> Profile.viewLaw UnitDraw Reg (scope b hash old word) i

abbrev Output := Data (BLSScalar × Option Published) ℕ FieldWord

def embed (z : Data (BLSScalar × Published) ℕ FieldWord) : Output :=
  (z.1,z.2.1,Timeout.includeReal z.2.2)

noncomputable def simulated (t : ℕ) : ProbComp Output :=
  Profile.AfterKey.after UnitDraw Reg Read (fun r k prior =>
    Timeout.atIssuer (U prior) K (t+1) (r.parameters k) r.cyclic)

theorem ordered (t : ℕ) :
    simulated b hash old t =ᵈ (do
      let word ← $ᵗ FieldWord
      (fun z => retain Prep word (R,z)) <$>
        Timeout.retained (scope b hash old word) R K (t+1)) := by
  have fixed (word : FieldWord) (k : BLSScalarˣ) :
      Timeout.atIssuer (U (Prep word ((R).parameters k)).2) K (t+1) ((R).parameters k) (R).cyclic =
        Timeout.atIssuer (scope b hash old word) K (t+1) ((R).parameters k) (R).cyclic :=
    PublicInput.capped_eq (U (Prep word ((R).parameters k)).2) (scope b hash old word)
      R R K (t+1) ((R).parameters k).issuer ((R).parameters k).issuer ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine (order UnitDraw Reg Read ($ᵗ FieldWord) Prep (read_law b hash old) _).trans ?_
  simp only [byTape,Sample.Setup.joint,pure_bind,Functor.map_map,fixed]
  exact EvalDistEq.rfl

theorem issuer_read (i : Inputs ℕ) (which : i = I ∨ i = J) (t : ℕ) :
    tv (embed <$> real b hash old i) (simulated b hash old t) ≤ Row.nonceFee t := by
  let : MeasurableSpace Output := ⊤
  rw [tv,measureETVDist_congr EvalDistEq.rfl (ordered b hash old t),real,map_bind]
  refine (weighted ($ᵗ FieldWord) ($ᵗ FieldWord) _ _ (fun _ => Row.nonceFee t) ?_).trans ?_
  · intro word _
    have h := (Independent.distance_map
      (fun z : Timeout.Retained => retain Prep word (R,z)) _ _).trans
      (nonce_live b hash old word i which t)
    simp only [Profile.viewLaw,Profile.live,Sample.Setup.joint,pure_bind,Functor.map_map] at h ⊢
    exact h
  · rw [same,zero_add]
    exact average_le _ _ (fun _ _ => le_rfl)

end IssuerRow

end DeviceBinding.SharpDate.Privacy

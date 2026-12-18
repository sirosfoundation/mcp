-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyAnchoredCost
import DeviceBinding.SharpPrivacyList
import DeviceBinding.SharpHonestCommonTimeout

/-! The public commitment-filtered simulator lifted to the actual live
observation, and to a common two-issuance history with a single show.
The cap is at least one, so a failed point test is never a timeout. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace Supplied

open Alphabet (Labels Words)

namespace Anchored
open Sampled Honest.Online Timeout Keyed.Live

variable (index : Cover.Prepared.Metadata) (listing : Listing)
    {Raw : Type} (s : Scope) (R : Registration Raw) (m : ℕ)

/-- Metadata and enumeration for the public inputs. Only the occupied
rows in scope must have known commitment metadata. -/
def Prepared : Prop :=
  ∀ p, R.Installed p → ∀ n ∈ support (s.nonce p),
    let keys := listing p (s.range p) n (s.prior p)
    (∀ j, (s.prior p j).isSome → j ∈ keys) ∧
      Cover.Prepared.Known index (s.range p) n (s.prior p) keys ∧ keys.length ≤ m

noncomputable def fee (t : ℕ) : ℝ≥0∞ :=
  timeoutFee m (t+1) * ((m : ℝ≥0∞) / blsOrder)

variable [DecidableEq Address]

noncomputable def kernel : Timeout.Kernel :=
  fun cap p d n hash cyclic start =>
    capped p d n hash cyclic start
      (Cover.Prepared.book index d n start (listing p d n start)) cap

variable (sound : Cover.Prepared.Sound index)
    (info : Prepared index listing s R m) (t : ℕ)

local notation "K" => kernel index listing
local notation "ε" => fee m t

include sound info

theorem close (k : BLSScalarˣ) :
    CloseAt s R K (t+1) ε k := by
  intro n hn w ready
  let p := R.parameters k
  obtain ⟨listed,known,size⟩ := info _ (R.installed k) n hn
  let : MeasurableSpace (Option Full) := ⊤
  rw [tv,measureETVDist_comm]
  exact tv_bound p (s.range p) n s.hash R.cyclic (s.prior p) w k index
    (listing p (s.range p) n (s.prior p)) ready sound listed known size t

variable (i j : Inputs Raw)

theorem live (ok : ∀ p, R.Installed p → good s R i p) :
    tv ((fun z => includeReal (verifier s R z)) <$>
        R.sampled (R.replayHolder (plan s i))) (retained s R K (t+1)) ≤ ε ∧
    tv (some <$> coinReal s R i) (simulate s R K (t+1)) ≤ ε := by
  have cmp := close index listing s R m sound info t
  have E := (projected s R i).map includeReal
  rw [Functor.map_map] at E
  let : MeasurableSpace Retained := ⊤
  rw [tv,measureETVDist_congr E EvalDistEq.rfl]
  exact ⟨joint s R i K _ ε ok cmp,sampled s R i K _ ε ok cmp⟩

theorem common (side : Bool)
    (ok : ∀ p, R.Installed p → good s R i p ∧ good s R j p) :
    tv (Common.Capped.embed <$> Common.sampled s R i j side)
      (Common.Capped.simulate s R i j K (t+1)) ≤ ε :=
  Common.Capped.bound s R i j side K _ ε ok (close index listing s R m sound info t)

end Anchored
end Supplied

end DeviceBinding.SharpDate.Privacy

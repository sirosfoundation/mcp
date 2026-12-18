-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeTallyLaw
import DeviceBinding.SharpReplayBitBound

/-! The return bit has an operational meaning. Tests on the visible view
and execution count can be evaluated together with actual framed recovery
using the public sampler. This is a joint law before any conditioning. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Exp" => Sample.Recorded.reference Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
variable (limit : Option ℕ)
local notation "Fee" => publicCost (wordsAt limit) r.hash
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 limit

local notation "View" => view R r i dummy path
local notation "Hit" => Sample.Recorded.hits Draw Regs V
local notation "Read" => Profile.Lookups.read path
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Read r

local notation "Simple" => Sample.Setup.trial Draw Regs V 3 limit
variable (q : ℕ) (bound : ∀ params, (path params).length ≤ q)

local notation "Kernel" => publicTally limit r.hash

local notation "T" => withTally R r i dummy path limit
local notation "Cap" => Profile.Lookups.simulate Draw Regs r path (fun _ => none)
include ok bound

theorem recovered_test (test : Ordinary Raw → ℕ → Prop) :
    Pr{let z ← Whole}[
      test (observe r (inspect r (first z))) z.2.2.2 ∧
        verified r (z.1,z.2.2) ∧ returnedFrame r (z.1,z.2.2)] =
    Pr{let z ← View >>= withReport Kernel}[test z.1 z.2.1 ∧ z.2.2 = true] := by
  rw [← (public_tally R r i dummy path ok limit).prEvent_eq,withTally,prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  exact and_congr_right (fun _ => (flag_frame R r i dummy path ok limit q bound hz).symm)

theorem tally_sim : tv T (Sim >>= withReport Kernel) = Hit :=
  (tally_distance R r i dummy path ok limit Sim).trans
    (hit_distance R r i dummy path ok q bound).symm

theorem tally_bounded (m : ℕ) (size : ∀ params, (path params).toFinset.card ≤ m)
    (k : ℕ) :
    tv (includeReport <$> T) (Cap ((m+1)^3*k) >>= timeoutReport Kernel) ≤
      ((2 : ℝ≥0∞)^k)⁻¹ :=
  report_bounded R r i dummy path Kernel ok (public_tally R r i dummy path ok limit)
    q bound m size k

omit ok bound [DecidableEq Address] in
theorem tally_fresh_error (v : Ordinary Raw) (old : Fin 3 → Option FieldWord)
    (seen : priceInputs r.hash v = some old) (a : Replay.Words)
    (raw : visibleWords r.hash v = some a)
    (clear : ∀ j, old j = none) (enough : 3 ≤ limit.getD 3) :
    Pr{let y ← Kernel v}[y.2 = false] ≤ 3 * Replay.HonestRun.maximum := by
  rw [publicTally,seen,raw,tallyWith]
  refine prEvent_bind_le_of_forall_le _ _ _ (fun ex => ?_)
  rw [bind_pure_comp,prEvent_map]
  exact bitAt_miss_le limit old a clear enough

end DeviceBinding.SharpDate.Bridge

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayRowPrice
import DeviceBinding.SharpReplaySupport

/-! Equality in distribution of the unfiltered first-accepting experiment
with uniform positional rows and the three first alternative words. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)


local notation "V" => setting p d n hash
local notation "F" => table p d n hash cyclic w r
local notation "idx" => fun (i : Fin 3) (z : Run) => RunOut.idx z i
local notation "ver" => verRun (q := 6) V

local notation "cmp" => fun (i : Fin 3) => PairSlot.compat (slots i)
local notation "run" => runAt p d n hash cyclic w r
local notation "passed" => eligible F (idx) (cmp)

noncomputable def result (c : Row) (z : Picks) : Raw × ℕ :=
  let t := (z.1.map (fun rs => (c,F c,rs))).filter (FirstAccepting.keep (idx) (cmp))
  ((Trace.recover c (F c),t.map (algOut V)),z.2)

def saved (y : Raw × ℕ) : Candidate := (keep y.1,y.2)
local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "B" => simulateQ (cacheFirst (fun _ => none)) (augmented p d n hash P)

local notation "R" => full p d n hash (fun _ => none) P 3
local notation "T" => trial p d n hash (fun _ => none) P 3
local notation "finish" => result p d n hash cyclic w r

theorem picked (c : Row) (z : Picks) :
    (saved (finish c z)).1.2.isSome = true ↔ passed c z := by
  rcases z with ⟨_ | rs,t⟩
  · simp [saved,keep,result,eligible]
  · by_cases hk : FirstAccepting.keep (idx) (cmp) (c,F c,rs) = true <;>
      simp [saved,keep,result,eligible,hk]

variable [DecidableEq Address]

theorem full_rows (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    R =ᵈ (do let c ← $ᵗ Row; finish c <$> run c) := by
  refine (ResetPolicy.attempt_eagerTable fixedTape (posRun V B 6)
    (Trace.algorithm V slots 6)).trans ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const
    (fixedTape.eagerTable (posRun V B 6)) _)
  suffices lift : ∀ a b : ProbComp (Raw × ℕ), a = b → a =ᵈ b by
    apply lift
    apply OracleComp.bind_congr_of_forall_mem_support _
    intro G hG
    rw [frozen p d n hash cyclic w r hG]
    refine Eq.trans (Trace.on_table V slots 6 F) ?_
    refine bind_congr fun c => ?_
    rw [ite_eq_left (center p d n hash cyclic w r x ready c)]
    rfl
  rintro a _ rfl
  exact EvalDistEq.refl a


theorem trial_rows (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    T =ᵈ (do let c ← $ᵗ Row; (saved ∘ finish c) <$> run c) := by
  change (saved <$> R) =ᵈ _
  have law := (full_rows p d n hash cyclic w r x ready).map saved
  rw [map_bind] at law
  simpa only [Functor.map_map,Function.comp_def] using law

end HonestRun
end DeviceBinding.SharpDate.Replay

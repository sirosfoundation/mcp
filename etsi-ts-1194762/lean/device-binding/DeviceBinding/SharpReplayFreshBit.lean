-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayReturnBit
import DeviceBinding.SharpHonestNoContact

/-! The retained word triple determines the conditional distribution
of the candidate indicator on a fresh eligible run. No independence of
that indicator from the retained answers is required. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem bool_law (P Q : ProbComp Bool)
    (yes : Pr{let b ← P}[b = true] = Pr{let b ← Q}[b = true]) :
    P =ᵈ Q := by
  classical
  have other (U : ProbComp Bool) :
      Pr{let b ← U}[b = false] = 1 - Pr{let b ← U}[b = true] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ (fun b => by cases b <;> simp)
  have both (t : Bool) : Pr{let b ← P}[b = t] = Pr{let b ← Q}[b = t] := by
    cases t
    · rw [other,other,yes]
    · exact yes
  apply EvalDistEq.of_forall_prEvent_eq
  intro test
  rw [prEvent_eq_tsum_ite,prEvent_eq_tsum_ite]
  exact tsum_congr (fun t => by rw [both t])

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)

local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "run" => runAt p d n hash cyclic w r
local notation "finish" => result p d n hash cyclic w r

theorem row_returnBit (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) (c : Row) :
    (fun z => (saved (finish c z)).1.2.isSome) <$> run c =ᵈ returnBit (answers c) := by
  apply bool_law
  rw [prEvent_map,returnBit_rate,
    prEvent_congr _ _ _ (picked p d n hash cyclic w r c)]
  exact (row_price p d n hash cyclic w r x ready c).2.1

variable [DecidableEq Address] (prior : Honest.Table)
local notation "T" => trial p d n hash prior P 3

theorem fresh_joint (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)
    (fresh : ∀ i, prior (Q i) = none) :
    (fun z => (z.1.1,z.2,z.1.2.isSome)) <$> T =ᵈ (do
      let o ← original p d n hash prior P
      let ok ← returnBit o.2
      pure (o,4,ok)) := by
  let kernel (o : Decor) : ProbComp (Decor × ℕ × Bool) := do
    let ok ← returnBit o.2
    pure (o,4,ok)
  have origin := original_law p d n hash prior P 3 (three_budget p d n hash cyclic w r)
  refine EvalDistEq.trans ?_ (origin.bind_left kernel)
  rw [bind_map_left,Honest.trial_fresh p d n hash cyclic w r prior fresh]
  have law := trial_rows p d n hash cyclic w r x ready
  refine (law.map _).trans ?_
  refine EvalDistEq.trans ?_ (law.symm.bind_left (fun z => kernel z.1.1))
  rw [map_bind,bind_assoc]
  refine EvalDistEq.bind_right _ (fun c => ?_)
  rw [Functor.map_map,bind_map_left]
  let o : Decor := (A (answers c),answers c)
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const (run c) (kernel o)).symm
  have bit := (row_returnBit p d n hash cyclic w r x ready c).map
    (fun b => (o,(4 : ℕ),b))
  rw [Functor.map_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at bit
  refine EvalDistEq.trans ?_ bit
  rw [map_eq_bind_pure_comp]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
  change (pure (o,z.2,(saved (finish c z)).1.2.isSome) : ProbComp (Decor × ℕ × Bool)) =ᵈ _
  rw [(row_price p d n hash cyclic w r x ready c).1 z hz]
  exact EvalDistEq.rfl

end DeviceBinding.SharpDate.Replay.HonestRun

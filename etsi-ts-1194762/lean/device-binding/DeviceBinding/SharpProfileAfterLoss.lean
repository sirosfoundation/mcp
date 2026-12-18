-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileAfterView

/-! The contact marker uses only the lookup output and published
view. Forgetting the random tape preserves the exact distance. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace AfterKey

variable {Raw I H T : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Table)) (coins : ProbComp T)
    (prepare : T → Parameters → H × Table)

    (r : Rules) (i : Inputs Raw) [DecidableEq Address]
local notation "S" => scope r prepare
local notation "U" => Prefix.scope r
local notation "W" => runs draw reg read r i
local notation "Real" => realView draw reg read r i
local notation "Sim" => publicView draw reg read r
local notation "D" => tv Real Sim
local notation "Hot" => Prefix.contact r i
local notation "Y" => Prefix.accepts r i
local notation "G" => Prefix.returns r i
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
variable (law : ∀ p, read p =ᵈ (fun t => prepare t p) <$> coins)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
include law ok

theorem exact_loss : D = Pr{let z ← W}[Hot z] := by
  let test := fun z : (H × Table) × Registration Raw × Profile.Visible =>
    Exact.detected (U z.1.2) z.2.2.2.2
  have real := real_law draw reg read coins prepare r i law ok
  have sim := sim_law draw reg read coins prepare r law
  have bound : Exact.Charge test
      (coins >>= fun t => retain prepare t <$> viewLaw draw reg (S t) i)
      (coins >>= fun t => retain prepare t <$> simulator draw reg (S t)) := by
    refine Exact.Charge.bind coins _ _ fun t => ?_
    let F := fun z : Registration Raw × Profile.Visible => Exact.detected (S t) z.2.2.2
    have row : Exact.Charge F
        (Sample.Setup.joint draw reg (fun R => coinReal (S t) R i))
        (simulator draw reg (S t)) := by
      refine Exact.Charge.bind draw _ _ ?_
      intro u
      exact (Exact.coin_show (S t) (reg u) i (ok u)).post (Prod.mk (reg u)) F
        (fun _ => Iff.rfl)
    let eq := projection draw reg (S t) i
    have h : Exact.Charge F (viewLaw draw reg (S t) i) (simulator draw reg (S t)) := by
      let : MeasurableSpace (Registration Raw × Profile.Visible) := ⊤
      constructor
      · rw [tv,measureETVDist_congr eq EvalDistEq.rfl,eq.prEvent_eq]
        exact row.bound
      · exact row.never
    exact h.post (retain prepare t) test (fun _ => Iff.rfl)
  let : MeasurableSpace ((H × Table) × Registration Raw × Profile.Visible) := ⊤
  trans Pr{let z ← Real}[test z]
  · rw [tv,measureETVDist_congr real sim,real.prEvent_eq]
    exact bound.exact_tv
  rw [realView,prEvent_map]
  rfl

theorem cache {m : ℕ} (size : ∀ t ∈ support coins, ∀ u p, (reg u).Installed p →
    CacheSize (prepare t p).2 m) :
    D ≤ NonceContact.fee32 m := by
  rw [exact_loss draw reg read coins prepare r i law ok,
    (run_law draw reg read coins prepare r i law).prEvent_eq]
  apply prEvent_bind_le_of_support
  intro t ht
  rw [prEvent_map,(Capped.clip_law draw reg (S t) i ok).prEvent_eq,prEvent_map]
  exact contact_bound draw reg (S t) i ok m (size t ht) (fun _ _ _ => EvalDistEq.rfl)

end AfterKey

end DeviceBinding.SharpDate.Profile

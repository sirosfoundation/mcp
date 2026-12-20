-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayMatch
import DeviceBinding.SharpVecCapture
import DeviceBinding.SharpVecCommonClient

/-! A selected wallet run from a given logical cache. Both ordinary
and audited observations retain the same prior replies. The guard
abort keeps the front and returns the initial table unchanged. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

abbrev Audited (L N D : ℕ) :=
  Privacy.Observation L N D × Option (Replay.Saved L N D) × ℕ

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) [DecidableEq (Address L N D)] (initial : Table L N D)
local notation "P" => Replay.threeCalls p n hash cyclic w
local notation "C" => Replay.cappedTrial p n hash initial


noncomputable def auditAt (r : Draw p) : ProbComp (Audited L N D) :=
  let f := prepared p n hash w r
  if keep p w r.t r.rho then
    (fun z => ((f,restore p n hash initial z.1.1),some z.1,z.2)) <$> C (P r) 3 3
  else pure ((f,none,initial),none,0)

noncomputable def audited : ProbComp (Audited L N D) :=
  draws p >>= auditAt p n hash cyclic w initial

theorem audited_project :
    Prod.fst <$> audited p n hash cyclic w initial =ᵈ Privacy.withFront p n hash cyclic w initial := by
  rw [audited,Privacy.withFront,map_bind]
  refine EvalDistEq.bind_right _ (fun r => ?_)
  let f := prepared p n hash w r
  by_cases go : keep p w r.t r.rho = true
  · have law := Replay.capped_original p n hash initial (P r) 3 3
      (Replay.three_budget p n hash cyclic w r)
    rw [read_original p n hash cyclic w r initial go,← map_eq_pure_bind]
    simp only [auditAt,ite_eq_left go,Functor.map_map]
    have projected := law.map (fun o => (f,restore p n hash initial o))
    rw [Functor.map_map] at projected
    exact projected
  · simp only [auditAt,readPacket,ite_eq_right go,map_pure,pure_bind]
    exact EvalDistEq.rfl

section Match
variable {Raw : Type} (x : BLSScalar) (policy : Policy L Raw)
    (i j : Holder L Raw) (a b : Entry L Raw) (side : Bool)
local notation "W" => chosen i j a b side

theorem auditAt_match (left : Cleared p policy i) (right : Cleared p policy j)
    (ha : Logged p x policy i.raw i.point a) (hb : Logged p x policy j.raw j.point b)
    (ready : Ready p W x) (r : Draw p) {z}
    (hz : z ∈ support (auditAt p n hash cyclic W initial r)) :
    z.2.1.bind Prod.snd ≠ none ↔
      ∃ s, z.2.1 = some s ∧ FirstMatch p n hash x policy i j a b side r.rho s := by
  by_cases go : keep p W r.t r.rho = true
  · rw [auditAt,ite_eq_left go,support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    simp only [Option.bind_some,Option.some.injEq,exists_eq_left',
      ← Option.isSome_iff_ne_none]
    exact
      match_iff p n hash cyclic x policy i j a b side r initial left right ha hb ready go hy
  · rw [auditAt,ite_eq_right go,support_pure,Set.mem_singleton_iff] at hz
    rw [hz]
    simp

end Match

end DeviceBinding.SharpVec.Honest.Online.Common

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayTrial
import DeviceBinding.SharpVecComplete
import DeviceBinding.SharpBridgeTallyStep

/-! A fixed eligible wallet tape as a public three-read prover. The
verifier recovers its answers from that very cache. Claims on this
program do not drop failed draws from the randomized wallet. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Honest.Draw p)

local notation "Q" => Honest.queries p n hash cyclic w r

def respond (a : Words) : Packet L N D :=
  Honest.answer p n hash cyclic w r (a 0) (a 1) (a 2)

local notation "A" => respond p n hash cyclic w r

theorem key_read (o : Packet L N D) : key p n hash o = Honest.readQueries p n hash o := by
  funext i
  fin_cases i <;> rfl

theorem respond_key (a : Words) : key p n hash (A a) = Q := by
  rw [key_read]
  exact Honest.readback p n hash cyclic w r _ _ _

theorem respond_accepted (x : BLSScalar) (ready : Honest.Ready p w x) (go : Honest.keep p w r.t r.rho = true) (a : Words) :
    Accepted p n hash x (A a,a) :=
  Honest.complete p n hash cyclic w r (oracle (A a,a)) x ready go

def threeCalls : Prover L N D := do
  let a ← WordReader.collect Q
  pure (A a)

local notation "P" => threeCalls p n hash cyclic w r

theorem three_budget : IsQueryBoundP P (fun t => t.isRight = true) 3 := by
  refine (isQueryBoundP_congr_pred (p := (· matches .inr _)) fun t => by cases t <;> rfl).mp ?_
  exact isQueryBoundP_bind (m := 0) (WordReader.calls (R := FieldWord) Q)
    (fun _ _ => isQueryBoundP_pure _ _ 0)

variable [DecidableEq (Address L N D)] (σ : Table L N D)

theorem three_law :
    original p n hash σ P =
      (do let z ← (simulateQ roImpl (WordReader.collect Q)).run σ
          pure (A z.1,z.1)) := by
  simp only [original,Decoration.original,threeCalls,simulateQ_bind,StateT.run_bind,
    simulateQ_pure,StateT.run_pure,bind_assoc,pure_bind]
  apply OracleComp.bind_congr_of_forall_mem_support _
  rintro ⟨a,c⟩ ha
  have hc := (WordReader.collect_run_support Q σ ha).1
  rw [respond_key, ← WordReader.steps Q,WordReader.collect_run_cached Q c a hc,pure_bind]

theorem three_pass (x : BLSScalar) (ready : Honest.Ready p w x) (go : Honest.keep p w r.t r.rho = true) :
    ∀ z ∈ support (trial p n hash σ P 3), Accepted p n hash x z.1.1 := by
  have law := original_law p n hash σ P 3 (three_budget p n hash cyclic w r)
  intro z hz
  have mem : z.1.1 ∈ support ((fun a => a.1.1) <$> trial p n hash σ P 3) := by
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  rw [support_eq_of_evalDistEq law,three_law,mem_support_bind_iff] at mem
  obtain ⟨a,_,ha⟩ := mem
  rw [support_pure,Set.mem_singleton_iff] at ha
  rw [ha]
  exact respond_accepted p n hash cyclic w r x ready go a.1

end DeviceBinding.SharpVec.Replay

namespace DeviceBinding.SharpVec.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Only the original three verifier replies and visible prior lookups
enter the sampler for the actual four-execution cutoff. -/
def tallyAt {L N D : ℕ} (old : Fin 3 → Option FieldWord) (o : Replay.Decor L N D) :
    ProbComp (Replay.Decor L N D × ℕ × Bool) := do
  let extra ← $ᵗ Replay.Words
  let bit ← SharpDate.Bridge.bitAt (some 3) old o.2
  pure (o,SharpDate.Bridge.wordsAt (some 3) old extra,bit)

end DeviceBinding.SharpVec.Bridge

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayTrial
import DeviceBinding.SharpHonestSupport

/-! A fixed eligible wallet tape as a public three-read prover. The
verifier recovers its answers from that very cache. Claims on this
program do not drop failed draws from the randomized wallet. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)

local notation "Q" => Honest.queries p d n hash cyclic w r

def respond (a : Words) : Packet :=
  Honest.answer p d n hash cyclic w r (a 0) (a 1) (a 2)

local notation "A" => respond p d n hash cyclic w r

theorem respond_key (a : Words) : key p d n hash (A a) = Q := by
  let z : Decor := (A a,a)
  have read := Honest.replay p d n hash cyclic w r (oracle z)
  have h : A a = wallet p d n hash (oracle z) cyclic w r.t r.rho r.tape := rfl
  rw [h]
  refine Eq.trans ?_ read
  funext i
  fin_cases i <;> rfl

theorem respond_accepted (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) (a : Words) :
    Accepted p d n hash x (A a,a) :=
  complete p d n hash (oracle (A a,a)) cyclic w r.t r.rho r.tape x ready

def threeCalls : Prover := do
  let a ← WordReader.collect Q
  pure (A a)

local notation "P" => threeCalls p d n hash cyclic w r

theorem three_budget : IsQueryBoundP P (fun t => t.isRight = true) 3 := by
  refine (isQueryBoundP_congr_pred (p := (· matches .inr _)) fun t => by cases t <;> rfl).mp ?_
  exact isQueryBoundP_bind (m := 0) (WordReader.calls (R := FieldWord) Q)
    (fun _ _ => isQueryBoundP_pure _ _ 0)

variable [DecidableEq Address] (σ : Table)

theorem three_law :
    original p d n hash σ P =
      (do let z ← (simulateQ roImpl (WordReader.collect Q)).run σ
          pure (A z.1,z.1)) := by
  simp only [original,Decoration.original,threeCalls,simulateQ_bind,StateT.run_bind,
    simulateQ_pure,StateT.run_pure,bind_assoc,pure_bind]
  apply OracleComp.bind_congr_of_forall_mem_support _
  rintro ⟨a,c⟩ ha
  have hc := (WordReader.collect_run_support Q σ ha).1
  rw [respond_key, ← WordReader.steps Q,WordReader.collect_run_cached Q c a hc,pure_bind]

theorem three_pass (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    ∀ z ∈ support (trial p d n hash σ P 3), Accepted p d n hash x z.1.1 := by
  have law := original_law p d n hash σ P 3 (three_budget p d n hash cyclic w r)
  intro z hz
  have mem : z.1.1 ∈ support ((fun a => a.1.1) <$> trial p d n hash σ P 3) := by
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  rw [support_eq_of_evalDistEq law,three_law,mem_support_bind_iff] at mem
  obtain ⟨a,_,ha⟩ := mem
  rw [support_pure,Set.mem_singleton_iff] at ha
  rw [ha]
  exact respond_accepted p d n hash cyclic w r x ready a.1

end DeviceBinding.SharpDate.Replay

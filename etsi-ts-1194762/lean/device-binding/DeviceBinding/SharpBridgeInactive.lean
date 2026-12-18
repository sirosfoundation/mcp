-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgePacket

/-! A rejected marker still incurs the initial complete execution.
The point test fails before any sibling search, independently of
the three retained challenge words and of the prior table. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Rewinding AnswerTape Socket.FirstAccepting.RunLimit
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    [DecidableEq Address] (prior : Honest.Table) (P : Replay.Prover) (q : ℕ)

theorem inactive_run {z} (hz : z ∈ support (Replay.trial p d n hash prior P q))
    (off : ¬ live z.1.1.1) : z.2 = 1 ∧ z.1.2 = none := by
  rw [Replay.trial,support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  rw [Replay.full,Trace.replay,support_eq_of_evalDistEq
    (ResetPolicy.attempt_eagerTable fixedTape (posRun _ _ _) _)] at hu
  simp only [Trace.on_table,mem_support_bind_iff] at hu
  obtain ⟨F,_,c,_,hr⟩ := hu
  split at hr
  next ok =>
    rw [support_map] at hr
    obtain ⟨v,_,rfl⟩ := hr
    simp only [accRun,Bool.and_eq_true] at ok
    exact (off ok.1).elim
  next =>
    rw [support_pure,Set.mem_singleton_iff] at hr
    subst u
    exact ⟨rfl,rfl⟩

theorem inactive_capped (t : ℕ) {z}
    (hz : z ∈ support (Replay.cappedTrial p d n hash prior P q t))
    (off : ¬ live z.1.1.1) : z.2 = 1 ∧ z.1.2 = none := by
  rw [support_eq_of_evalDistEq (Replay.capped_law p d n hash prior P q t),support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  have original : (keepOriginal (t+1) u).1.1.1 = u.1.1.1 := by
    unfold keepOriginal
    split <;> rfl
  rw [original] at off
  have h := inactive_run p d n hash prior P q hu off
  rw [keepOriginal,ite_eq_right (show ¬ t+1 < u.2 by rw [h.1]; omega)]
  exact h

end DeviceBinding.SharpDate.Bridge

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.SharpVecExampleLive
import DeviceBinding.SharpVecReplayAudit

/-! Reuse a reachable logical cache on the same supported draw of the
five-coordinate fixture. The three recorded words, including the DATE
reply, are read back unchanged and the keyed verifier still accepts.
Replay cannot return a complete sibling set in this test. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Online.Common
open SharpDate.Replay.HonestRun.Pad (price)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis) (side : Bool)
    (n : PluginNonce) (hash : Digest 5 2 2) (t : SharpDate.Tape date)
local notation "P" => config b
local notation "W" => walletCredential b side
local notation "R" => tape b t
local notation "Q" => queries P n hash b.cyclic W R

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

theorem tape_supported : R ∈ support (draws P) := by
  simp only [draws,mem_support_bind_iff,support_pure,Set.mem_singleton_iff]
  exact ⟨(R).rho,mem_support_uniformSample _,(R).t.shift,mem_support_uniformSample _,
    (R).t.r₁,mem_support_uniformSample _,(R).t.r₂,mem_support_uniformSample _,
    (R).t.mask,mem_support_uniformSample _,(R).t.holderMask,mem_support_uniformSample _,
    (R).tape,mem_support_uniformSample _,rfl⟩

variable [DecidableEq (Address 5 2 2)]
local notation "Read" => readPacket P n hash b.cyclic W
local notation "Run" => auditAt P n hash b.cyclic W
local notation "E" => (fun _ : Address 5 2 2 => (none : Option FieldWord))

theorem occupied_show :
    ∃ z ∈ support (threeRead P n hash b.cyclic W E),
      Accepted P n hash 1 z ∧
      (∃ word, z.2 (Q 2) = some word ∧ (roStep (Q 2)).run z.2 = pure (word,z.2)) ∧
      Read z.2 R = pure z ∧
      Pr{let u ← Run z.2 R}[u.2.1.bind Prod.snd ≠ none] = 0 ∧
      Pr{let u ← Run z.2 R}[u.2.2 = 4] = price (z.2 ∘ Q) := by
  let go := kept b side t
  obtain ⟨z,hz⟩ := support_nonempty (Read E R)
  have read := (read_support P n hash b.cyclic W R E hz).2.2
  rw [ite_eq_left go] at read
  obtain ⟨a,ha⟩ := read.1 0
  obtain ⟨c,hc⟩ := read.1 1
  obtain ⟨d,hd⟩ := read.1 2
  have cached (i : Fin 3) (word : FieldWord) (h : z.2 (Q i) = some word) :
      (roStep (Q i)).run z.2 = pure (word,z.2) := by
    simp [roStep,h,StateT.run_bind,StateT.run_get]
  refine ⟨z,?_,(succeeds_iff P n hash b.cyclic W 1 R E (ready b side) hz).mpr go,
    ⟨d,hd,cached 2 d hd⟩,?_,?_⟩
  · unfold threeRead
    rw [mem_support_bind_iff]
    exact ⟨R,tape_supported b t,hz⟩
  · unfold readPacket
    rw [ite_eq_left go]
    simp only [cached 0 a ha,cached 1 c hc,cached 2 d hd,pure_bind]
    have same := read.2 _ (total_extends z.2)
    unfold wallet at same
    rw [total_extends _ _ _ ha,total_extends _ _ _ hc,total_extends _ _ _ hd] at same
    exact congrArg pure (Prod.ext same.symm rfl)
  · have blocked : ¬ ∀ i, z.2 (Q i) = none :=
      fun h => Option.some_ne_none d (hd.symm.trans (h 2))
    have rates := auditAt_rates P n hash b.cyclic W z.2 1 (ready b side) R
    simpa only [go,true_and,ite_true,ite_eq_right blocked] using rates

end DeviceBinding.SharpVec.Honest.Example

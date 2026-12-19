-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmFrame
import DeviceBinding.SharpVecReplayLoss

/-! A keyed score on the original three challenges and the actual
PM verifier on the fourth. All four addresses determine the nonce. -/

namespace DeviceBinding.SharpVec.WithPm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)


local notation "V" => (setting p n hash pm)

noncomputable def key (o : Submission L N D k) : Fin 4 → Hash L N D :=
  let s := (input p n hash o).pm pm
  Fin.cases (.inl (pm.payload s ((pm.fs p.bases.pg).firstMsg s o.proof)))
    (fun i => .inr (Replay.key p n hash o.packet i))

theorem hash_key (o : Submission L N D k) (a : Words) (i : Fin 4) :
    (V).hashOf i (o,a) = key p n hash pm o i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact old_keys p n hash pm (o,a) j

def Accepted (x : BLSScalar) (z : Out L N D k) : Prop :=
  Replay.Accepted p n hash x (tail z) ∧
    (pm.fs p.bases.pg).accepts ((input p n hash z.1).pm pm) z.1.proof
      (bbsScalarView (z.2 0)) = true

theorem decision (x : BLSScalar) (z : Out L N D k) :
    Accepted p n hash pm x z ↔
      (V).accepts z z.2 = true ∧ keyedCheck p x z.1.packet.points = true := by
  rw [Accepted,Replay.decision,
    ← compactScalarWordFS_accepts (pm.fs p.bases.pg) _ z.1.proof (z.2 0)]
  simp only [StarSetting.accepts, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨O,A⟩,K⟩,M⟩
    refine ⟨⟨O,?_⟩,K⟩
    intro i _
    cases i using Fin.cases with
    | zero => exact M
    | succ j => exact A j (List.mem_finRange _)
  · rintro ⟨⟨O,A⟩,K⟩
    exact ⟨⟨⟨O,fun i _ => A i.succ (List.mem_finRange _)⟩,K⟩,A 0 (List.mem_finRange _)⟩

theorem one_nonce (m n : PluginNonce) (o u : Submission L N D k) (i j : Fin 4)
    (h : key p m hash pm o i = key p n hash pm u j) : m = n := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact congrArg PolynomialPseudonymPortStatement.nonce (pm.payload_inj (Sum.inl.inj h)).1
  · have contra : true = false := congrArg Sum.isLeft h
    contradiction
  · have contra : false = true := congrArg Sum.isLeft h
    contradiction
  · rename_i i j
    exact Replay.one_nonce p hash m n o.packet u.packet i j (Sum.inr.inj h)

end DeviceBinding.SharpVec.WithPm

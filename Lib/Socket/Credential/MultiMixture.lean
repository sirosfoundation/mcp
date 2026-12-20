-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiUniform

/-! The public success flag suffices for the split. The conditional draw can depend on the private key in the proof. -/
namespace Socket.Credential.MultiUser
open Socket.Credential Star Socket OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


variable {D M R : Type} [Fintype D] [SampleableType D] [Inhabited R]
    (f : M → D → Option R) (grant : M → ProbComp Bool)
theorem mixture_law (m : M)
    (flag : ((fun d => (f m d).isNone) <$> ($ᵗ D)) =ᵈ (fun b => !b) <$> grant m) :
    (f m <$> ($ᵗ D)) =ᵈ Tree.mixture (fun z => pending (f z)) grant m := by
  refine (pending_law (f m)).trans ?_
  refine EvalDistEq.trans (flag.bind_left
    (fun b => if b then pure none else some <$> pending (f m))) ?_
  rw [Tree.mixture,bind_map_left]
  apply EvalDistEq.bind_right
  rintro (_|_) <;> exact EvalDistEq.rfl

def accepted (f : M → ProbComp Bool) (m : M) := (fun b => !b) <$> f m

theorem flagLaw (q : M → ProbComp Bool) (m : M) :
    q m =ᵈ (fun b => !b) <$> accepted q m := by
  rw [accepted,Functor.map_map]
  have E : (fun a : Bool => !!a) = id := by funext a; cases a <;> rfl
  rw [E,id_map]
theorem rejected (q : M → ProbComp Bool) (m : M) :
    Pr{let b ← accepted q m}[b = false] = Pr{let b ← q m}[b = true] := by
  simp [accepted]
end Socket.Credential.MultiUser

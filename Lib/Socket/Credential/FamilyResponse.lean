-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilySchedule

/-! Conditional challenge reuse. For two honest inputs with a common
public reconstruction rule, translate the independent mask at each
realized challenge. The translation preserves the first message, so
the same lookup, guard, reply and cache update are observed. -/

namespace Socket.Credential.Response
open OracleComp OracleSpec
variable {M T C Y : Type}
    (first : M → T) (rebuild : C → M → T)
    (u v : C → (M ≃ M)) (reply : T → C)

def Consistent : Prop := ∀ c m, rebuild c (u c m) = first m

def change (m : M) : M :=
  let c := reply (first m)
  (v c).symm (u c m)

theorem same (a : Consistent first rebuild u) (b : Consistent first rebuild v)
    (m : M) : first (change first u v reply m) = first m := by
  let c := reply (first m)
  rw [← b c,change,Equiv.apply_symm_apply]
  exact a c m

theorem reverse (a : Consistent first rebuild u) (b : Consistent first rebuild v) :
    Function.LeftInverse (change first v u reply) (change first u v reply) := by
  intro m
  have E := same first rebuild u v reply a b m
  simp only [change] at E ⊢
  rw [E,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

variable [SampleableType M]
def play (view : T → C → M → ProbComp Y) : ProbComp Y := do
  let m ← $ᵗ M
  let t := first m
  view t (reply t) (u (reply t) m)

theorem two (a : Consistent first rebuild u) (b : Consistent first rebuild v)
    (view : T → C → M → ProbComp Y) :
    play first u reply view =ᵈ play first v reply view := by
  let f := change first u v reply
  have bij : Function.Bijective f :=
    ⟨(reverse first rebuild u v reply a b).injective,
      (reverse first rebuild v u reply b a).surjective⟩
  let endAt (m : M) := view (first m) (reply (first m)) (v (reply (first m)) m)
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective bij).bind_left endAt
  rw [bind_map_left] at law
  refine EvalDistEq.trans ?_ law
  unfold play
  refine EvalDistEq.bind_right _ fun m => ?_
  have E := same first rebuild u v reply a b m
  change view (first m) (reply (first m)) (u (reply (first m)) m) =ᵈ
    view (first (f m)) (reply (first (f m))) (v (reply (first (f m))) (f m))
  unfold f
  rw [E]
  simp only [change,Equiv.apply_symm_apply]
  exact EvalDistEq.rfl

theorem fresh (a : Consistent first rebuild u) (c : C)
    (view : T → C → M → ProbComp Y) :
    play first u (fun _ => c) view =ᵈ
      ($ᵗ M >>= fun z => view (rebuild c z) c z) := by
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (u c).bijective).bind_left (fun z => view (rebuild c z) c z)
  rw [bind_map_left] at law
  refine EvalDistEq.trans ?_ law
  unfold play
  refine EvalDistEq.bind_right _ fun m => ?_
  rw [a c m]

end Socket.Credential.Response

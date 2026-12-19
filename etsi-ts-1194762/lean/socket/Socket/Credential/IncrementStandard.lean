-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementSimulation
import Socket.Credential.TypedPrivacyReuse

/-! # The standard two-stage simulator also has the required order. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq

private theorem ordinaryLaw (d : Description) (z : Stmt d) (pk : d.PK) :
    d.protocol.fake () (z,pk) =ᵈ
      ((Exchange.Shared.Transfer.original d).output z pk >>= fun p =>
        Restore.both d p.1 p.2 (Restore.fresh d z pk p.1 p.2)
          (packages (Exchange.Shared.fake d z p.1 p.2))) := by
  have E : (PublicSampler.protocol d (Exchange.Shared.Transfer.original d)).fake () (z,pk) =
      d.protocol.fake () (z,pk) := by
    unfold Description.protocol
    rw [simulated_eq]
    rfl
  rw [← E]
  refine (Restore.simulated d z pk (Exchange.Shared.Transfer.original d)).trans ?_
  refine ((afterSampler d z (Exchange.Shared.Transfer.original d) pk).bind_left (Restore.add d z pk)).trans ?_
  rw [bind_assoc]
  refine EvalDistEq.bind_right _ fun p => ?_
  exact (Restore.shuffle d z pk p.1 p.2 (packages (Exchange.Shared.fake d z p.1 p.2))).symm

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
variable (z : Issue.Stmt (install d e)) (pk : d.PK)
theorem standard_law :
    (D).protocol.fake () (z,pk) =ᵈ
      (d.protocol.fake () (prior d e z,pk) >>= add d e z) := by
  refine (ordinaryLaw D z pk).trans ?_
  refine EvalDistEq.trans ?_ (((ordinaryLaw d (prior d e z) pk).bind_left (add d e z)).symm)
  simp only [Restore.both,bind_assoc,bind_map_left]
  refine EvalDistEq.bind_right ((Exchange.Shared.Transfer.original d).output (prior d e z) pk) fun p => ?_
  refine EvalDistEq.bind_right (Restore.fresh d (prior d e z) pk p.1 p.2) fun cd => ?_
  let u := p.1
  let v := p.2
  let f := Exchange.Shared.fake D z u v (0 : Fin (d.P+1))
  let g := packages (Exchange.Shared.fake d (prior d e z) u v)
  let merge := fun b ys => (pure (insert d e (Restore.joinAll d u v cd ys) b) : ProbComp (Visible.Full D))
  refine EvalDistEq.trans ?_ ((EvalDistEq.bind_bind_swap f g merge).trans ?_)
  · change (Restore.joinAll D u v cd <$> (f >>= fun b =>
      Fin.cons (α := Exchange.Shared.Local D) b <$> g)) =ᵈ _
    rw [map_bind]
    refine EvalDistEq.bind_right f fun b => ?_
    erw [Functor.map_map, map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right g fun ys => ?_
    change (pure (Restore.joinAll D u v cd (Fin.cons (α := Exchange.Shared.Local D) b ys)) :
      ProbComp (Visible.Full D)) =ᵈ _
    erw [pack d e u v cd b ys]
  · refine EvalDistEq.bind_right g fun ys => ?_
    change (f >>= fun b => merge b ys) =ᵈ (insert d e (Restore.joinAll d u v cd ys) <$> f)
    erw [map_eq_bind_pure_comp]
    rfl


end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedWallet
import Socket.Credential.WordReader
import Socket.Credential.MixedReplayContract

/-! # The common decision of an ordered verifier and a replay layout

An installer proves pointwise agreement on total functions, for all
submitted packets, including refusal and every possible verifier coin.
The decision law then agrees from any actual prior cache. Preloading
is an analysis step only. It does not equate the two final tables. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star OracleObservation

variable {ι Front H Chal Out : Type} {Reply : ι → Type} {M : ℕ}
    {Stmt Proof Commit : Fin M → Type}
    (S : StarSetting M Stmt Proof Commit H Chal Out)
    (V : Ordered.Observer Front Reply H Chal) (read : Out → Option (Ordered.Packet Front Reply))

def decidePacket (o : Out) : Program H Chal Bool :=
  match read o with
  | none => pure false
  | some x => if V.release x then VerifySchedule.verify (V.verify x.1) x.2 else pure false

variable [DecidableEq Chal]

def Aligned : Prop :=
  ∀ (o : Out) (f : H → Chal) b, b ∈ support (simulateQ (fnImpl f) (decidePacket V read o)) →
    b = S.accepts o (fun i => f (S.hashOf i o))

variable [DecidableEq H] [SampleableType Chal]

def positive (r : Ordered.Report Front Reply H Chal) : Bool := r.2.1.getD false

omit [DecidableEq Chal] in
theorem decision (o : Out) (σ : Cache H Chal) :
    positive <$> Ordered.finish V (read o,σ) = output (decidePacket V read o) σ := by
  cases h : read o with
  | none => simp [Ordered.finish,decidePacket,h,output,positive]
  | some x =>
    cases ok : V.release x <;>
      simp [Ordered.finish,decidePacket,h,ok,output,positive,Functor.map_map]

/-- Every submitted packet is tested, whether or not its fields are
well formed. Verifier reads may hit old cells or add new ones. -/
theorem decision_law (align : Aligned S V read) (o : Out) (σ : Cache H Chal) :
    positive <$> Ordered.finish V (read o,σ) =ᵈ
      (fun z => S.accepts o z.1) <$> (seqFin fun i => roStep (S.hashOf i o)).run σ := by
  let keys := fun i => S.hashOf i o
  let row : Program H Chal (Fin M → Chal) := WordReader.collect keys
  rw [decision]
  refine (discard row (decidePacket V read o) σ).symm.trans ?_
  have step : simulateQ roImpl row = seqFin (fun i => roStep (S.hashOf i o)) :=
    WordReader.steps keys
  rw [← step]
  simp only [output,simulateQ_bind,StateT.run_bind,map_eq_bind_pure_comp,bind_assoc]
  apply EvalDistEq.bind_congr_of_support
  intro z hz
  have cells := (WordReader.collect_run_support keys σ hz).1
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const
    ((simulateQ roImpl (decidePacket V read o)).run z.2)
    (pure (S.accepts o z.1)))
  refine EvalDistEq.bind_congr_of_support _ fun y hy => ?_
  have pair := supported_fixed (decidePacket V read o) z.2 y.2 y.1 hy
  let f := fun h => (y.2 h).getD (Classical.arbitrary Chal)
  have agrees : Agrees f y.2 := by intro h b e; simp [f,e]
  have atKeys : (fun i => f (S.hashOf i o)) = z.1 :=
    funext fun i => agrees _ _ (pair.1 _ _ (cells i))
  have eq := align o f y.1 (pair.2 f agrees)
  rw [atKeys] at eq
  simp [eq]

end Socket.Credential.Mixed

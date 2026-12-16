-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedProbeJoint

/-! # Repeating the three-role probe on its actual prior table

A new mask cannot change an occupied branch or its child. A failed
first attempt forces another refusal. A successful first attempt
leaves room for an additional verifier query, whose answer must persist.
-/

namespace Socket.Credential.OrderedProbe
open OracleComp OracleSpec FiniteProbe ENNReal
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def initial (v : Bool) (σ : Table) : State := (some ((v,[]),()),σ)

def trial (v extra : Bool) (σ : Table) : ProbComp Output :=
  Ordered.real (observer extra) prover (pure (initial v σ)) schedule

def call (m extra : Bool) (σ : Table) : ProbComp Output := do
  let r ← $ᵗ Bool
  trial (masked m r) extra σ

theorem warm (v p c b y : Bool) (σ : Table) (hc : σ .core = some c)
    (hp : σ .prior = some p) (hb : σ .branch = some b) (hy : σ (.child b) = some y) :
    Ordered.expose <$> Ordered.process prover (pure (initial v σ)) schedule =
      pure ((if y then some (expand (pack v c p b y)) else none), σ) := by
  simp only [Ordered.process,schedule,List.foldl_cons,List.foldl_nil,initial,pure_bind,
    Ordered.realStep,prover,Ordered.append,Ordered.push,Option.map_some,List.nil_append,
    List.cons_append,ask,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,roImpl,StateT.run_bind,
    StateT.run_pure,map_bind,map_pure,bind_assoc]
  rw [Derived.roStep_run_cached _ _ hc,pure_bind,Derived.roStep_run_cached _ _ hp,pure_bind,
    Derived.roStep_run_cached _ _ hb,pure_bind,Derived.roStep_run_cached _ _ hy,pure_bind,
    Derived.roStep_run_cached _ _ hy,pure_bind]
  cases y <;> simp only [ite_true,ite_false,Bool.false_eq_true,simulateQ_pure,
    StateT.run_pure,map_pure]
  all_goals rfl

theorem occupied (v p c b y extra : Bool) :
    trial v extra (written p c b y) =
      showReport <$> finish extra (result v p c b y) := by
  rw [trial,Ordered.real,warm v p c b y (written p c b y) rfl rfl rfl (Function.update_self ..),pure_bind,
    ← final_step v p c b y extra]
  cases y <;> rfl

theorem refused (m p c b extra : Bool) :
    let σ := written p c b false
    call m extra σ =ᵈ (pure ((none,σ),none,σ) : ProbComp Output) := by
  simp only [call,occupied,(late _ _ _ _ _).1,map_pure]
  exact EvalDistEq.bind_const _ _

theorem refused_failure (m p c b extra : Bool) :
    Pr{let z ← call m extra (written p c b false)}[¬ Ordered.Success false z] = 1 := by
  rw [(refused m p c b extra).prEvent_eq]
  simp [Ordered.Success]

theorem fresh_audit (v p c b : Bool) :
    let σ := written p c b true
    trial v true σ =
      (fun a => ((some (expand (pack v c p b true)),σ),some a,
        Function.update σ Key.audit (some a))) <$> ($ᵗ Bool) := by
  dsimp only
  rw [occupied,additional,Functor.map_map]
  rfl

/-- After a first check with a fresh audit reply, rechecking on the
actual final table gives the same decision even under a new mask. -/
theorem reuse_audit (v p c b a : Bool) :
    let σ := Function.update (written p c b true) Key.audit (some a)
    trial v true σ = pure ((some (expand (pack v c p b true)),σ),some a,σ) := by
  let σ := Function.update (written p c b true) Key.audit (some a)
  have hc : σ .core = some c := rfl
  have hp : σ .prior = some p := rfl
  have hb : σ .branch = some b := rfl
  have hy : σ (.child b) = some true := by
    change written p c b true (.child b) = some true
    exact Function.update_self ..
  have ha : σ .audit = some a := Function.update_self ..
  dsimp only
  rw [trial,Ordered.real,warm _ _ _ _ _ σ hc hp hb hy,pure_bind]
  simp only [ite_true,Ordered.finish,observer,expand,pack,VerifySchedule.verify,verify,ask,
    simulateQ_bind,simulateQ_spec_query,simulateQ_pure,roImpl,StateT.run_bind,
    StateT.run_pure,pure_bind,bind_assoc]
  rw [Derived.roStep_run_cached _ _ hc,pure_bind,Derived.roStep_run_cached _ _ hp,pure_bind,
    Derived.roStep_run_cached _ _ hb,pure_bind,Derived.roStep_run_cached _ _ hy,pure_bind,
    Derived.roStep_run_cached _ _ hy,pure_bind]
  simp [roImpl,Derived.roStep_run_cached _ _ ha]
  rfl

end Socket.Credential.OrderedProbe

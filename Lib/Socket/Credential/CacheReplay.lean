-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Probability

/-! # Reconstruct the original verifier answers including prior hits

A live verifier can read a fresh cell behind the phase-one cache.
The observed answer then comes from the cache. Erasing the hidden
read preserves the merged state, including on repeated addresses. -/

open OracleComp OracleSpec ENNReal Rewinding AnswerTape
namespace Socket.Credential.Trace
open Star FirstAccepting

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
    (σ : Cache H Chal)

theorem one_read (h : H) (s : FiatShamir.Fork.SimState Unit H Chal) :
    (fun z => ((σ h).getD z.1, mergeC σ z.2)) <$> (liveP (.inr ((),h))).run s =ᵈ
      (roStep h).run (mergeC σ s) := by
  cases hs : σ h with
  | none =>
    have eq := combinedP_proj σ (.inr h) s
    simp only [combinedP, roImpl, hs] at eq
    rw [← eq]
    exact EvalDistEq.refl _
  | some a =>
    have known : mergeC σ s h = some a := by simp [mergeC,hs]
    simp only [roStep, StateT.run_bind, StateT.run_get,pure_bind,known,StateT.run_pure]
    cases hq : s.1 ((),h) with
    | some b => simp [liveP,hq]
    | none =>
      simp only [liveP,StateT.run_mk,hq,map_bind,map_pure]
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Chal : ProbComp _) _)
      refine EvalDistEq.bind_right _ fun b => ?_
      have same : mergeC σ (s.1.cacheQuery ((),h) b, s.2 ++ [((),h)]) = mergeC σ s := by
        funext x
        by_cases hx : x = h
        · subst x
          simp [mergeC,hs]
        · have ne : ((),x) ≠ ((),h) := fun e => hx (congrArg Prod.snd e)
          simp [mergeC,QueryCache.cacheQuery,Function.update_of_ne ne]
      rw [same]
      exact EvalDistEq.refl _

def adjust {m : ℕ} (a : Fin m → H) (ω : Fin m → Chal) := fun i => (σ (a i)).getD (ω i)

theorem reads : ∀ {m : ℕ} (a : Fin m → H) (s : FiatShamir.Fork.SimState Unit H Chal),
    (fun z => (adjust σ a z.1,mergeC σ z.2)) <$>
      (seqFin fun i => liveP (.inr ((),a i))).run s =ᵈ
    (seqFin fun i => roStep (a i)).run (mergeC σ s)
  | 0, a, s => by
    have e : adjust σ a Fin.elim0 = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [seqFin,e]
  | _+1, a, s => by
    simp only [seqFin,StateT.run_bind,StateT.run_pure,map_bind,map_pure]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (one_read σ (a 0) s) _)
    rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun z => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (reads (fun i => a i.succ) z.2) _)
    rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun u => ?_
    have e : adjust σ a (Fin.cons z.1 u.1) =
        Fin.cons ((σ (a 0)).getD z.1) (adjust σ (fun i => a i.succ) u.1) := by
      funext i
      cases i using Fin.cases <;> simp [adjust]
    dsimp only
    rw [e]

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {Out : Type}
    (S : StarSetting m Stmt Proof Commit H Chal Out)

def fromLive (r : Out × (Fin m → Chal)) :=
  (r.1, adjust σ (fun i => S.hashOf i r.1) r.2)

theorem phase2_law (oa : OracleComp (ProverSpec H Chal) Out) :
    (fun z => fromLive σ S z.1) <$>
      (simulateQ liveP (proveVerify S (simulateQ (cacheFirst σ) oa))).run (∅, []) =ᵈ
        game2 S σ oa := by
  simp only [proveVerify, simulateQ_bind,simulateQ_pure,StateT.run_bind,
    liveP_liftProver_cacheFirst,simulateQ_liveP_seqFin,StateT.run_pure,map_bind,map_pure]
  rw [game2,← phase2_proj σ oa,bind_map_left]
  refine EvalDistEq.bind_right _ fun z => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_left (reads σ (fun i => S.hashOf i z.1) z.2) _)
  rw [bind_map_left]
  exact EvalDistEq.refl _

end Socket.Credential.Trace

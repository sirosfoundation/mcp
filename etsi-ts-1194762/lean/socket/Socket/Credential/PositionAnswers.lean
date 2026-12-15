-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.CacheReplay
import Star.PosRun.Bound

/-! # Original answers reconstructed from the first positional run

No verifier address is queried twice to expose the answers. For a
bounded prover every index is present. The fallback handles syntactically
possible malformed lookup rows only. -/

open OracleComp OracleSpec ENNReal Rewinding AnswerTape
namespace Socket.Credential.Trace
open Star FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  (S : StarSetting m Stmt Proof Commit H Chal Out)

def recover {q : ℕ} (c : Fin (q+m) → Chal) (r : RunOut m q Out) : Out × (Fin m → Chal) :=
  (r.out, fun i => ((r.idx i).map c).getD default)

omit [DecidableEq H] [Fintype Chal] [SampleableType Chal] in
theorem recover_accept {q : ℕ} (c : Fin (q+m) → Chal) (r : RunOut m q Out)
    (acc : accRun S c r = true) :
    S.accepts r.out (recover c r).2 = true := by
  simp only [accRun, Bool.and_eq_true, List.all_eq_true] at acc
  simp only [StarSetting.accepts, Bool.and_eq_true, List.all_eq_true]
  refine ⟨acc.1,fun i hi => ?_⟩
  have g := acc.2 i hi
  cases h : r.idx i with
  | none => simp [h] at g
  | some j => simpa [recover,h,goodAt] using g

omit [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] in
theorem recover_law (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    (h : IsQueryBoundP P (fun t => t.isRight = true) q) (c : Fin (q+m) → Chal) :
    recover c <$> posRun S P q c =ᵈ
      Prod.fst <$> (simulateQ (posImpl c) (liveRun S P)).run' 0 := by
  rw [posRun_eq,StateT.run'_eq,run_posImpl_liveRun]
  refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
  simp only [prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z hz => ?_
  have eq : recover c (runOut S q (z.1,z.2.1)) = z.1 := by
    refine Prod.ext rfl ?_
    funext i
    obtain ⟨j,_,hj,_,hv⟩ := runOut_idx S P h c hz i
    simp only [recover,hj,Option.map_some,Option.getD_some,hv]
  rw [eq]

omit [DecidableEq Chal] in
theorem positional_law (σ : Cache H Chal)
    (oa : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    (hq : IsQueryBoundP (simulateQ (cacheFirst σ) oa) (· matches .inr _) q) :
    (do
      let c ← $ᵗ (Fin (q + m) → Chal)
      (fromLive σ S ∘ recover c) <$> posRun S (simulateQ (cacheFirst σ) oa) q c) =ᵈ
        game2 S σ oa := by
  let P := simulateQ (cacheFirst σ) oa
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
    UniformAnswerMeasure.ofFiniteNonempty _
  have hP : IsQueryBoundP P (fun t => t.isRight = true) q :=
    (isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hq
  have hpos : (do
        let c ← $ᵗ (Fin (q + m) → Chal)
        (simulateQ (posImpl c) (liveRun S P)).run' 0) =ᵈ liveRun S P :=
    (EvalDistEq.bind (uniformSample_evalDistEq_answerTape (q + m)) fun _ =>
      EvalDistEq.refl _).trans
      (posImpl_uniform (liveRun S P) (q + m) (liveRun_isQueryBoundP S P hP))
  have law := (hpos.trans (wrapImpl_evalDistEq (liveRun S P)).symm).map
    (fun z => fromLive σ S z.1)
  rw [liveRun_wrap,map_bind] at law
  refine EvalDistEq.trans ?_ (law.trans (phase2_law σ S oa))
  refine EvalDistEq.bind_right _ fun c => ?_
  simpa only [Functor.map_map,Function.comp_def] using
    (recover_law S P q hP c).map (fromLive σ S)

end Socket.Credential.Trace

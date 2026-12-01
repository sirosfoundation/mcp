-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Prover
import VCVio.OracleComp.EvalDist.Sum
import VCVio.OracleComp.EvalDist.Measure

/-!
# P1.28 `privOfChallenge`, the perfect half

From every cache `σ`, an attempt of the Fiat–Shamir prover is: commit `(a, st)`; the oracle's
answer `(c, σ₁) ← K a` at `hashIn s a` (a cached answer, or a fresh uniform one); the response.
The challenge depends on `a`, but only through `K`, which does not depend on the witness:

* `fixChal`: if, for every fixed challenge, the first message and the response have the same
  distribution for two witnesses, so do `(a, K a, response)`. For a fixed output
  `(a₀, (c₀, σ₀), z₀)` only the paths with `c = c₀` contribute, so the response may be taken at
  `c₀`, and then `K a` commutes with the response (`EvalDistEq.bind_bind_swap`).
* `run_fsRun_succ`: an attempt from cache `σ` in this form;
* `privPerfect`: by induction on the attempts, `PrivPerfect` from `WIPerChallenge`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

/-- Equal point masses give equal distributions. -/
theorem evalDistEq_of_forall_eq {α : Type} (mx my : ProbComp α)
    (h : ∀ x, Pr{let y ← mx}[y = x] = Pr{let y ← my}[y = x]) : mx =ᵈ my :=
  EvalDistEq.of_forall_prEvent_eq fun p => by
    classical
    have h1 := prEvent_eq_tsum_ite mx p
    have h2 := prEvent_eq_tsum_ite my p
    simp only [h] at h1
    exact h1.trans h2.symm

/-- Point masses after a common draw, compared draw by draw. -/
theorem prEvent_bind_congr_eq {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β) (t : β)
    (h : ∀ x, Pr{let y ← f x}[y = t] = Pr{let y ← g x}[y = t]) :
    Pr{let y ← mx >>= f}[y = t] = Pr{let y ← mx >>= g}[y = t] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_congr fun x => by rw [h x]

/-- **The challenge may depend on the first message through a witness-free `K`.** -/
theorem fixChal {A S C T Z : Type} (com₁ com₂ : ProbComp (A × S)) (r₁ r₂ : S → C → ProbComp Z)
    (K : A → ProbComp (C × T))
    (h : ∀ c, (com₁ >>= fun x => r₁ x.2 c >>= fun z => pure (x.1, z)) =ᵈ
      (com₂ >>= fun x => r₂ x.2 c >>= fun z => pure (x.1, z))) :
    (com₁ >>= fun x => K x.1 >>= fun y => r₁ x.2 y.1 >>= fun z => pure (x.1, y, z)) =ᵈ
      (com₂ >>= fun x => K x.1 >>= fun y => r₂ x.2 y.1 >>= fun z => pure (x.1, y, z)) := by
  refine evalDistEq_of_forall_eq _ _ fun t₀ => ?_
  obtain ⟨a₀, y₀, z₀⟩ := t₀
  have key : ∀ (com : ProbComp (A × S)) (r : S → C → ProbComp Z),
      Pr{let t ← com >>= fun x => K x.1 >>= fun y => r x.2 y.1 >>= fun z => pure (x.1, y, z)}[
        t = (a₀, y₀, z₀)] =
      Pr{let t ← (com >>= fun x => r x.2 y₀.1 >>= fun z => pure (x.1, z)) >>= fun az =>
        K az.1 >>= fun y => pure (az.1, y, az.2)}[t = (a₀, y₀, z₀)] := by
    intro com r
    simp only [bind_assoc, pure_bind]
    refine prEvent_bind_congr_eq _ _ _ _ fun x => ?_
    calc _ = Pr{let t ← K x.1 >>= fun y => r x.2 y₀.1 >>= fun z => pure (x.1, y, z)}[
          t = (a₀, y₀, z₀)] := by
          refine prEvent_bind_congr_eq _ _ _ _ fun y => ?_
          by_cases hy : y = y₀
          · rw [hy]
          · simp [hy]
      _ = _ := (EvalDistEq.bind_bind_swap (K x.1) (r x.2 y₀.1)
          fun y z => pure (x.1, y, z)).prEvent_eq _
  rw [key com₁ r₁, key com₂ r₂]
  exact (EvalDistEq.bind (h y₀.1) fun _ => EvalDistEq.rfl).prEvent_eq _

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- The lazily sampled oracle passes a lifted computation through, cache unchanged. -/
theorem roImpl_liftComp {α : Type} (oa : ProbComp α) (σ : Cache H Chal) :
    (simulateQ roImpl (liftComp oa (unifSpec + (H →ₒ Chal)))).run σ =
      (fun a => (a, σ)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing σ with
  | pure x => simp
  | query_bind t g ih =>
    simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
    have hq : (simulateQ roImpl (liftComp (liftM (unifSpec.query t) : ProbComp _)
        (unifSpec + (H →ₒ Chal)))).run σ = (fun a => (a, σ)) <$> liftM (unifSpec.query t) := by
      simp only [liftComp_query]
      change (simulateQ roImpl (liftM ((unifSpec + (H →ₒ Chal)).query (.inl t)))).run σ = _
      rw [simulateQ_spec_query]
      simp [roImpl]
    rw [hq, bind_map_left, map_bind]
    exact bind_congr fun u => ih u σ

variable {Stmt Wit Commit St Resp Proof : Type} {relB : Stmt → Wit → Bool}

/-- One attempt and the rest, from cache `σ`. -/
theorem run_fsRun_succ (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB)
    (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit) (n : ℕ) (σ : Cache H Chal) :
    (simulateQ roImpl (ep.fsRun hashIn s w (n + 1))).run σ =
      (ep.ids.commit s w >>= fun x => (roStep (hashIn s x.1)).run σ >>= fun y =>
        ep.ids.respond s w x.2 y.1 >>= fun z => pure (x.1, y, z)) >>= fun t =>
        match t.2.2 with
        | some z => pure (some (ep.toProof t.1 t.2.1.1 z), t.2.1.2)
        | none => (simulateQ roImpl (ep.fsRun hashIn s w n)).run t.2.1.2 := by
  simp only [EntryProver.fsRun, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left,
    bind_assoc, pure_bind]
  refine bind_congr fun x => ?_
  obtain ⟨a, st⟩ := x
  rw [simulateQ_spec_query]
  refine bind_congr fun y => ?_
  refine bind_congr fun z => ?_
  cases z <;> simp

/-- **The perfect half of `privOfChallenge`.** -/
theorem privPerfect (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB)
    (hashIn : Stmt → Commit → H) (hwi : WIPerChallenge ep) :
    PrivPerfect (fun s w => relB s w = true) (ep.prove hashIn) := by
  intro s w w' hw hw' σ
  unfold EntryProver.prove
  induction ep.tries generalizing σ with
  | zero =>
    simp only [EntryProver.fsRun]
    exact EvalDistEq.rfl
  | succ n ih =>
    rw [run_fsRun_succ, run_fsRun_succ]
    refine EvalDistEq.bind (fixChal _ _ _ _ (fun a => (roStep (hashIn s a)).run σ)
      fun c => hwi s w w' hw hw' c) fun t => ?_
    obtain ⟨a, ⟨c, σ₁⟩, _ | z⟩ := t
    · exact ih σ₁
    · exact EvalDistEq.rfl

end Socket

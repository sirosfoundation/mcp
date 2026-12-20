-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedJoint
import Socket.Credential.OrderedProbe

/-! # The finite probe as an instance of the joint theorem

The final role chooses a child with a random branch, reads the child
twice, and rejects on false. Its child is fresh on the reached prefix.
The model executes the public roles from the actual received cache.
-/

namespace Socket.Credential.OrderedProbe
open OracleComp OracleSpec FiniteProbe OracleObservation ENNReal
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def model : Ordered.Model Bool Reply Key Bool :=
  fun i x σ => (simulateQ roImpl (prover i () x)).run σ

noncomputable def fee : Role → ℝ≥0∞
  | .last => (2 : ℝ≥0∞)⁻¹
  | _ => 0

def ready (_ : Bool) (_ : Sigma Reply) : Prop := True

def early (p c : Bool) : Table := Function.update (start p) Key.core (some c)

theorem reached (v p : Bool) (x : History) (σ : Table)
    (h : (some (x,()),σ) ∈ support (Ordered.process prover (pure (seed v p)) [.core,.prior])) :
    ∃ c, σ = early p c := by
  simp only [Ordered.process,List.foldl_cons,List.foldl_nil,seed,pure_bind,
    Ordered.realStep,prover,Ordered.append,Ordered.push,Option.map_some,ask,simulateQ_bind,
    simulateQ_spec_query,simulateQ_pure,roImpl,StateT.run_bind,StateT.run_pure,map_bind,map_pure,
    bind_assoc] at h
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left,mem_support_bind_iff] at h
  obtain ⟨c,_,h⟩ := h
  rw [Derived.roStep_run_cached _ _ (v := p) (by rfl),pure_bind,
    support_pure,Set.mem_singleton_iff] at h
  exact ⟨c,congrArg Prod.snd h⟩

private theorem single (x : History) (σ : Table) (i : Role) (k : Key)
    (hp : prover i () x = (do let a ← ask k; pure (some (response x.1 a))))
    (hv : ∀ t : Reply i, verify false x.1 ⟨i,t⟩ =
      (do let a ← ask k; pure (decide (t = response x.1 a)))) :
    Pr{let z ← (simulateQ roImpl (prover i () x)).run σ}[
      ¬ Ordered.Delivered (observer false) ready true i x.1 z] ≤ 0 := by
  refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr ?_)
  intro z hz bad
  simp only [hp,ask,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,roImpl,StateT.run_bind,
    StateT.run_pure,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨⟨a,τ⟩,ha,rfl⟩ := hz
  have cell : τ k = some a := by
    cases eq : σ k with
    | none =>
      rw [roStep_run_fresh _ _ eq,support_map] at ha
      obtain ⟨_,_,h⟩ := ha
      cases h
      exact Function.update_self ..
    | some r =>
      rw [Derived.roStep_run_cached _ _ eq,support_pure,Set.mem_singleton_iff] at ha
      cases ha
      exact eq
  apply bad
  refine ⟨_,rfl,trivial,?_,?_⟩
  · intro f hf b hb
    simp [observer,hv,ask,fnImpl,hf k a cell] at hb
    exact hb
  · intro _
    change VerifySchedule.Covered τ (verify false x.1 ⟨i,response x.1 a⟩)
    rw [hv]
    exact .read k a _ cell (.pure _)

private theorem delivered (v p c b : Bool) :
    Ordered.Delivered (observer false) ready true .last v
      (some (response v (Bool.xor b true)),written p c b true) := by
  have hb : written p c b true .branch = some b := rfl
  have hy : written p c b true (.child b) = some true := Function.update_self ..
  refine ⟨_,rfl,trivial,?_,?_⟩
  · intro f hf t ht
    simpa [observer,verify,ask,fnImpl,hf Key.branch b hb,hf (Key.child b) true hy] using ht
  · intro _
    simp only [observer,verify]
    refine .read Key.branch b _ hb (.read (Key.child b) true _ hy (.read (Key.child b) true _ hy ?_))
    simp
    exact .pure true

def final (v p c b y : Bool) : Option (Reply .last) × Table :=
  (if y then some (response v (Bool.xor b y)) else none,written p c b y)

theorem last_law (x : History) (p c : Bool) :
    (simulateQ roImpl (prover .last () x)).run (early p c) =
      (($ᵗ Bool) >>= fun b => final x.1 p c b <$> ($ᵗ Bool)) := by
  simp only [prover,ask,simulateQ_bind,simulateQ_spec_query,roImpl,StateT.run_bind]
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left]
  refine bind_congr fun b => ?_
  rw [roStep_run_fresh _ _ (by rfl),bind_map_left,map_eq_bind_pure_comp]
  refine bind_congr fun y => ?_
  rw [Derived.roStep_run_cached _ _ (v := y) (Function.update_self ..),pure_bind]
  cases y <;> simp only [ite_true,ite_false,Bool.false_eq_true,simulateQ_pure,StateT.run_pure]
  all_goals rfl

theorem last_cost (x : History) (p c : Bool) :
    Pr{let t ← (simulateQ roImpl (prover .last () x)).run (early p c)}[
      ¬ Ordered.Delivered (observer false) ready true .last x.1 t] ≤ (2 : ℝ≥0∞)⁻¹ := by
  rw [last_law]
  apply prEvent_bind_le_of_forall_le
  intro b
  rw [prEvent_map]
  refine (prEvent_mono _ _ (fun y => y = false) ?_).trans ?_
  · intro y h
    cases y
    · rfl
    · exact False.elim (h (delivered x.1 p c b))
  · rw [SampleableType.prEvent_uniformSample_eq_singleton]
    norm_num

private theorem last_position (past : List Role) (next : Ordered.Next schedule past .last) :
    past = [.core,.prior] := by
  obtain ⟨rest,h⟩ := next
  rcases past with _ | ⟨i,_ | ⟨j,_ | ⟨k,tail⟩⟩⟩
  · simp [schedule] at h
  · simp [schedule] at h
  · simp [schedule] at h
    rw [← h.1,← h.2.1]
  · have size := congrArg List.length h
    simp [schedule] at size

theorem local_honest (v p : Bool) (past : List Role) (i : Role)
    (next : Ordered.Next schedule past i) :
    Ordered.Honest (observer false) ready true prover (pure (seed v p)) past i (fee i) := by
  intro x w σ hz _
  cases w
  cases i with
  | core => exact single x σ .core .core rfl (fun _ => rfl)
  | prior => exact single x σ .prior .prior rfl (fun _ => rfl)
  | last =>
    rw [last_position past next] at hz
    obtain ⟨c,rfl⟩ := reached v p x σ hz
    exact last_cost x p c

theorem joint_seed (v p : Bool) :
    let view := Ordered.real (observer false) prover (pure (seed v p)) schedule
    Pr{let z ← view}[¬ Ordered.Success true z] ≤ (2 : ℝ≥0∞)⁻¹ ∧
      view =ᵈ Ordered.ideal (observer false) model (pure (Ordered.expose (seed v p))) schedule := by
  have localOk : ∀ past i, Ordered.Next schedule past i →
      Ordered.Local prover model (Ordered.process prover (pure (seed v p)) past)
        (Ordered.visible model (pure (Ordered.expose (seed v p))) past) i (fun _ _ => 0) := by
    intro past i _ x w σ _ _
    cases w
    exact (Session.same _).le
  obtain ⟨bound,same⟩ := Ordered.joint (observer false) prover model (pure (seed v p))
    (pure (Ordered.expose (seed v p))) schedule ready true fee (fun _ => 0) (local_honest v p)
    (fun _ _ _ => rfl) localOk
  have good : Ordered.Good (observer false) ready true [] (seed v p) :=
    ⟨(v,[]),(),rfl,rfl,by simp⟩
  constructor
  · simpa [schedule,fee,good] using bound
  · apply Session.eq_of_zero
    simpa [schedule,Session.same] using same

def publicModel (p : Bool) : ProbComp Output := do
  let v ← $ᵗ Bool
  Ordered.ideal (observer false) model (pure (Ordered.expose (seed v p))) schedule

theorem joint (m p : Bool) :
    Pr{let z ← observed m p false}[¬ Ordered.Success true z] ≤ (2 : ℝ≥0∞)⁻¹ ∧
      observed m p false =ᵈ publicModel p := by
  constructor
  · unfold observed
    apply prEvent_bind_le_of_forall_le
    exact fun r => (joint_seed (masked m r) p).1
  · have h : Function.Bijective (masked m) := by
      cases m
      · exact Function.bijective_id
      · exact Equiv.boolNot.bijective
    have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective h).bind_left
      (fun v => Ordered.ideal (observer false) model (pure (Ordered.expose (seed v p))) schedule)
    rw [bind_map_left] at law
    exact (EvalDistEq.bind_right ($ᵗ Bool) (fun r => (joint_seed (masked m r) p).2)).trans law

end Socket.Credential.OrderedProbe

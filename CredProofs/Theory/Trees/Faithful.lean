import CredProofs.Theory.Trees.Bound
import CredProofs.Theory.Trees.Uniform

/-! App. D.C. The positional run preserves the live acceptance probability. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec ENNReal

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

section stmts
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
def posRunFaithfulStatement (S : StarSetting m Stmt Proof Commit H Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let cr ← (do let c ← $ᵗ (Fin (q + m) → Chal); let r ← posRun S P q c; pure (c, r))}[
        accRun S cr.1 cr.2 = true] =
      Pr{let b ← starVerifyRun S P}[b = true]
end stmts

end Star

open OracleComp OracleSpec ENNReal AnswerTape

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(F) Faithfulness of the positional run.** -/
theorem posRunFaithful (S : StarSetting m Stmt Proof Commit H Chal Out) :
    posRunFaithfulStatement S := by
  intro P q hP
  let : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
    UniformAnswerMeasure.ofFiniteNonempty _
  have h : IsQueryBoundP P (fun t => t.isRight = true) q :=
    (isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hP
  have hW : (do let c ← $ᵗ (Fin (q + m) → Chal); (simulateQ (posImpl c) (liveRun S P)).run' 0)
      =ᵈ liveRun S P :=
    (EvalDistEq.bind (uniformSample_evalDistEq_answerTape (q + m)) fun _ => EvalDistEq.refl _).trans
      (posImpl_uniform (liveRun S P) (q + m) (liveRun_isQueryBoundP S P h))
  have hacc : ∀ (c : Fin (q + m) → Chal), ∀ z ∈ support ((simulateQ (posImpl c) (liveRun S P)).run 0),
      accRun S c (runOut S q z.1) = S.accepts z.1.1.1 z.1.1.2 := by
    intro c z hz
    rw [run_posImpl_liveRun, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact accRun_eq_accepts S P h c hy
  calc _ = prEvent ((fun y => S.accepts y.1.1 y.1.2 = true) <$>
          (do let c ← $ᵗ (Fin (q + m) → Chal); (simulateQ (posImpl c) (liveRun S P)).run' 0)) := by
        refine prEvent_bind_congr _ _ _ _ _ fun c => ?_
        simp only [posRun, StateT.run'_eq, bind_pure_comp, Functor.map_map]
        exact prEvent_congr_of_support _ _ _ fun z hz => by rw [hacc c z hz]
    _ = prEvent ((fun y => S.accepts y.1.1 y.1.2 = true) <$> liveRun S P) := hW _
    _ = _ := by simp only [starVerifyRun, Functor.map_map]

end Star

end CredProofs.Model.Trees

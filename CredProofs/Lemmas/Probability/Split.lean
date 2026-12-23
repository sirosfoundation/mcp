import CredProofs.Lemmas.Probability.Filtered

/-! App. D.E. Public readiness and a private draw conditional on success. -/
namespace CredProofs.Lemmas.Probability.Split
open OracleComp OracleSpec ENNReal MeasureTheory

open Filtered Distance Expectation Events

variable {D R : Type} [Fintype D] [SampleableType D] [Inhabited R] (f : D → Option R)
def liveDraw (d : D) : Prop := (f d).isSome = true
open Classical in
noncomputable def pending : ProbComp R :=
  if _h : Nonempty (Subtype (liveDraw f)) then
    letI : SampleableType (Subtype (liveDraw f)) := SampleableType.ofFintype _
    (fun d : Subtype (liveDraw f) => (f d.val).getD default) <$> ($ᵗ Subtype (liveDraw f))
  else pure default

theorem pending_law :
    (f <$> ($ᵗ D)) =ᵈ (do
      let b ← (fun d => (f d).isNone) <$> ($ᵗ D)
      if b then pure none else some <$> pending f) := by
  classical
  rw [map_eq_bind_pure_comp,bind_map_left]
  by_cases h : Nonempty (Subtype (liveDraw f))
  · let : SampleableType (Subtype (liveDraw f)) := SampleableType.ofFintype _
    let g : Subtype (liveDraw f) → ProbComp (Option R) := fun d => pure (some ((f d.val).getD default))
    refine EvalDistEq.trans ?_ ((uniformFilter_bind (liveDraw f) g (pure none)).trans ?_)
    · apply EvalDistEq.bind_right
      intro d
      by_cases ok : liveDraw f d
      · simp only [ok,dite_eq_left,g,Function.comp_apply]
        unfold liveDraw at ok
        cases e : f d <;> simp_all
      · simp only [ok,Function.comp_apply]
        unfold liveDraw at ok
        cases e : f d with
        | none => exact EvalDistEq.rfl
        | some a => exact (ok (by simp [e])).elim
    · apply EvalDistEq.bind_right
      intro d
      simp only [pending,dite_eq_left h,map_eq_bind_pure_comp]
      cases e : f d <;> simp [liveDraw,e,g,Function.comp_def]
  · apply EvalDistEq.bind_right
    intro d
    have H : ¬ liveDraw f d := fun a => h ⟨d,a⟩
    unfold liveDraw at H
    cases e : f d <;> simp_all

def mixture (grant : Law Bool) (out : Law R) : Law (Option R) := do
  if ← grant then return some (← out) else return none

omit [Inhabited R] in
theorem flag (grant : Law Bool) (eq : probability (f <$> ($ᵗ D)) (· = none) =
    probability grant (· = false)) :
    ((fun d => (f d).isNone) <$> ($ᵗ D)) =ᵈ (fun b => !b) <$> grant := by
  let L := (fun d => (f d).isNone) <$> ($ᵗ D)
  let R' := (fun b => !b) <$> grant
  have yes : probability L (· = true) = probability R' (· = true) := by
    simpa [L,R',probability] using eq
  apply Shuffled.evalDistEq_of_forall_eq
  rintro (_|_)
  · have no : (fun b : Bool => b = false) = (fun b : Bool => ¬ b = true) := by
      funext b
      cases b <;> simp
    rw [no,prEvent_not_eq_one_sub,prEvent_not_eq_one_sub]
    exact congrArg (fun t : Cost => 1-t) yes
  · exact yes

theorem split (grant : Law Bool) (eq : probability (f <$> ($ᵗ D)) (· = none) =
    probability grant (· = false)) :
    (f <$> ($ᵗ D)) =ᵈ mixture grant (pending f) := by
  refine (pending_law f).trans ?_
  refine EvalDistEq.trans ((flag f grant eq).bind_left
    (fun b => if b then pure none else some <$> pending f)) ?_
  rw [mixture,bind_map_left]
  apply EvalDistEq.bind_right
  rintro (_|_)
  · exact EvalDistEq.rfl
  · rw [map_eq_bind_pure_comp]
    exact EvalDistEq.rfl

omit [Inhabited R] in
theorem loss (grant : Law Bool) (out : Law R) :
    distance (some <$> out) (mixture grant out) ≤ probability grant (· = false) := by
  let : MeasurableSpace (Option R) := ⊤
  let v := fun (_ : Bool) => some <$> out
  let w := fun b : Bool => if b then (do return some (← out)) else pure none
  have E : distance (some <$> out) (mixture grant out) = distance (grant >>= v) (grant >>= w) :=
    distance_congr (EvalDistEq.bind_const _ _).symm EvalDistEq.rfl
  rw [E,← charge]
  apply integrate
  intro b _
  cases b
  · rw [fee_true rfl]
    exact measureETVDist_le_one _ _
  · rw [fee_false (by decide : ¬ true = false)]
    simp [v,w,map_eq_bind_pure_comp,distance_self]

end CredProofs.Lemmas.Probability.Split

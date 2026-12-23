import CredProofs.Statements
import Lean.Elab.Term

/- Only the type of the specialization is used. It must not depend on a proof
   of the claim. An instance checks all antecedents and the conclusion, a
   premise test checks just the antecedents. A drop refutes both the listed
   antecedent (one-based) and the conclusion and keeps every other antecedent. -/
namespace Sanity.Syntax
open Lean Meta Elab Term
private def checkForm (stx : Syntax) (includeLast : Bool) (drop : Nat) : TermElabM Expr := do
  let t ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  unless t.isLambda && (← isProp t.bindingDomain!) do throwError "expected one claim binder"
  let target ← withLocalDeclD t.bindingName! t.bindingDomain! fun h => do
    let body := t.bindingBody!.instantiate1 h
    let ty ← instantiateMVars (← inferType body)
    unless body.containsFVar h.fvarId! do throwError "specialization must use claim"
    if ty.containsFVar h.fvarId! || ty.hasExprMVar then throwError "non-closed specialization"
    return ty
  let mut tail := target
  let mut hyps := #[]
  while tail.isArrow do
    let p := tail.bindingDomain!
    unless ← isProp p do break
    hyps := hyps.push p
    tail := tail.bindingBody!
  if drop > hyps.size then throwError "no such antecedent"
  if hyps.isEmpty && !includeLast then throwError "no antecedent"
  let mut answer := if includeLast then (if drop > 0 then mkNot tail else tail) else mkConst ``True
  for i in [:hyps.size] do
    let j := hyps.size - (i+1)
    let p := hyps[j]!
    answer := mkAnd (if drop == j+1 then mkNot p else p) answer
  return answer
elab "instance% " t:term:max : term => checkForm t true 0
elab "premises% " t:term:max : term => checkForm t false 0
elab "drop% " n:num t:term:max : term => do
  if n.getNat == 0 then throwError "indices start at one"
  checkForm t true n.getNat
end Sanity.Syntax

open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

@[simp] theorem dd {A : Type} (x : Law A) : distance x x = 0 := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_self x
@[simp] theorem law {A : Type} (x : Law A) : sameLaw x x := by unfold sameLaw; rfl
@[simp] theorem atPoint {A : Type} (x : A) (p : A → Prop) [Decidable (p x)] :
    probability (pure x) p = if p x then 1 else 0 := prEvent_pure x p
theorem never {A : Type} (x : Law A) (p : A → Prop) (h : ∀ a, ¬p a) :
    probability x p = 0 := (OracleComp.prEvent_eq_zero_iff x p).2 fun a _ => h a
theorem always {A : Type} (x : Law A) (p : A → Prop) (h : ∀ a, p a) :
    probability x p = 1 := (OracleComp.prEvent_eq_one_iff x p).2 fun a _ => h a
theorem probOne {A : Type} (x : Law A) (p : A → Prop) :
    probability x p ≤ 1 := prEvent_le_one _
theorem distOne {A : Type} (x y : Law A) : distance x y ≤ 1 := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_le_one x y
theorem apart {A : Type} {x y : A} (h : x ≠ y) : distance (pure x) (pure y) = 1 := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  exact measureETVDist_pure_pure_of_ne h
end Sanity

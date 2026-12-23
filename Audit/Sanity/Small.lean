import Audit.Sanity.Support
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

-- POS Layout.date
example : Layout.date := rfl
-- POS Layout.separate
example : Layout.separate := by
  refine ⟨rfl,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> decide
-- POS Layout.shared
example : Layout.shared := by
  refine ⟨rfl,?_,rfl⟩
  funext i; fin_cases i <;> rfl
-- POS Layout.intervals
example : instance% (fun h : Layout.intervals => h (fun _ => 1) (fun _ => 2)) := by
  unfold Schemes.meets
  decide
-- POS Layout.commonRecord
example : instance% (fun h : Layout.commonRecord => h [(true,fun _ : Fin 1 => false)] true
    (fun _ => false)) := by simp [Schemes.sameRow]

-- POS Ex.honestOnly
example : Ex.honestOnly := by
  unfold Ex.honestOnly
  simp [Examples.maskedClaim,Examples.maskedCheck,Examples.maskedAuth]


def touch : Contact Bool Bool Bool :=
  ⟨pure true,pure true,pure true,id, fun _ => [false],[true], pure (true,true)⟩
-- POS Lem.contact
example : instance% (fun h : Lem.contact => h touch 1 0 0) := by
  classical
  simp [Contact.consistent,touch,possible]

def idBool (b : Bool) : Prop := b = true
def idPair (z : Bool × Bool) : Prop := z.1 = true
-- POS Lem.decisions
example : instance% (fun h : Lem.decisions => h (pure true) idBool idBool (fun _ => False)) := by
  simp

-- POS Lem.supplement
example : instance% (fun h : Lem.supplement => h (pure (true,some ()))
    (pure ([],false)) (fun _ _ => pure ([],false)) id
    (fun (l : List Bool) b => b ∉ l) 0 0 0) := by
  classical
  simp [CredProofs.succeeds]

-- POS EditRule.removeFailure
example : instance% (fun h : EditRule.removeFailure =>
    h (pure (true,false)) (pure true) Prod.fst idPair idBool 0) := by
  classical
  simp [idPair,idBool]

-- POS EditRule.removePrivacy
example : instance% (fun h : EditRule.removePrivacy =>
    h (pure (true,false)) (pure (true,false)) (pure true) (pure true) Prod.fst 0) := by
  simp
def edit : Edit :=
  ⟨Bool,Bool,Bool,Unit,pure true,pure true,idBool,id,idBool,pure (),fun _ => pure true,
    fun _ => pure true,fun _ y => y = true,fun _ => pure true⟩
def added : Added edit :=
  ⟨Unit, Unit, Unit, pure (), fun _ => ((),()), fun _ => ((),(),()), fun _ _ _ => True,
    fun _ _ _ => pure true, fun _ _ => pure true, fun _ _ y => y = true⟩
-- POS EditRule.attachFailure
example : instance% (fun h : EditRule.attachFailure => h edit added 0 0) := by
  classical
  simp [Edit.restriction, Edit.covered, Added.wired,Added.complete,added,Edit.failure,Edit.extended,edit,idBool]
-- POS EditRule.attachPrivacy
example : instance% (fun h : EditRule.attachPrivacy => h edit added (pure (true,true)) 0 0) := by
  simp [Edit.covered,Added.wired,Added.accurate,added,Edit.rebuild,Edit.extended,edit]
-- POS EditRule.prices
example : instance% (fun h : EditRule.prices => h (fun _ : Fin 2 => 1) (fun i => i)) :=
  ⟨Function.injective_id,le_rfl,fun _ => rfl⟩
end Sanity

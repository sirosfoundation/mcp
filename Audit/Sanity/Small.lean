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
open Model.Examples in
-- POS Ex.honestOnly
example : Ex.honestOnly := by
  unfold Ex.honestOnly
  refine ⟨by simp [Examples.maskedClaim,Examples.maskedCheck,Examples.maskedAuth],?_,?_⟩
  · intro T t p _
    refine ⟨fun _ _ => pure (some true),trivial,le_of_eq ?_⟩
    apply (OracleComp.prEvent_eq_zero_iff _ _).mpr
    rintro ⟨a,y,r⟩ h ⟨_,hn⟩
    simp [Challenge.run] at h
    exact hn ⟨true,by grind,rfl,rfl⟩
  · intro h
    obtain ⟨r,_,bad⟩ := h Unit (pure ()) (fun _ _ => (false,false)) trivial
    have eq : (maskedGame true).miss (pure ()) (fun _ _ => (false,false)) r = 1 := by
      apply (OracleComp.prEvent_eq_one_iff _ _).mpr
      rintro ⟨u,y,v⟩ hv
      simp [Challenge.run,maskedGame] at hv
      obtain ⟨w,_,rest⟩ := (mem_support_bind_iff _ _ _).mp hv
      have hh := OracleComp.eq_of_mem_support_pure _ rest
      cases hh
      exact ⟨⟨rfl,trivial⟩,fun ⟨_,_,a,b⟩ => Bool.noConfusion (a.symm.trans b)⟩
    rw [eq] at bad
    simp at bad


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
    @h (Bool × Bool) Bool Unit Bool (fun _ _ => True)
      (fun _ _ => pure true) (fun _ => pure true) 0) := by
  refine ⟨fun _ w _ => ⟨pure (true,w),pure (true,w),Prod.fst,?_,?_,?_⟩,?_⟩
  · exact law _
  · exact law _
  · exact (dd _).le
  · exact fun _ _ _ => (dd _).le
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
example : instance% (fun h : EditRule.attachPrivacy => h edit added (pure (true,true)) (fun k => k = fun x => edit.rebuild (edit.drop x)) 0 0) := by
  refine ⟨?_,?_,?_,?_,?_,rfl,fun x => edit.rebuild (edit.drop x),rfl,law _,?_⟩ <;>
    simp [Edit.covered,Added.wired,Added.accurate,added,Edit.rebuild,Edit.extended,edit]
-- POS EditRule.prices
example : instance% (fun h : EditRule.prices => h (fun _ : Fin 2 => 1) (fun i => i)) :=
  ⟨Function.injective_id,le_rfl,fun _ => rfl⟩
open CredProofs.Model.Trees.Star CredProofs.Model.Trees.Socket
def tinyStar : StarSetting 1 (fun _ => Unit) (fun _ => Bool) (fun _ => Unit) Unit Bool Unit where
  fs _ := ⟨fun _ _ => true,fun _ _ => (),fun _ x => x⟩
  stmt _ _ := ()
  proof _ _ := false
  hashIn _ _ _ := ()
  hashIn_inj _ _ _ _ _ _ := ⟨rfl,rfl⟩
  ok _ := true
def tinyTree : TreeLayout 1 Bool Unit 1 where
  proof _ := .tree 1 id ⟨fun _ => 2,fun _ => ⟨fun a b => a != b,1⟩⟩ Unit Bool
    (fun _ => Unit) ⟨fun _ _ => true,fun _ _ _ => (),fun _ _ b => b⟩ id (fun _ => false)

-- POS Lem.multiRound
example : premises% (fun h : Lem.multiRound => show
    (∀ i, (tinyTree.proof i).Consistent tinyStar) → (∀ i, (tinyTree.proof i).Bounded 1) →
    TreeExtracts tinyStar tinyTree (treeExtractor tinyStar tinyTree) from h tinyStar tinyTree 1) := by
  refine ⟨?_,?_,trivial⟩
  · intro i; change Fin 1 at i; fin_cases i
    exact fun _ _ => ⟨rfl,rfl,fun _ _ => ⟨rfl,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩⟩
  · intro i; fin_cases i
    refine ⟨le_rfl,fun j => ?_⟩
    change Fin 1 at j; fin_cases j
    refine ⟨by decide,?_,le_rfl,?_⟩
    · intro a; cases a <;> decide
    · intro a b; cases a <;> cases b <;> rfl

open Model.Examples.Separation in
-- POS Prop.knowledgeSeparation
example (u : Bool) : instance% (fun h : Prop.knowledgeSeparation =>
    h.2.2.2.2.2.2.2.2.1 (u,(),fun _ => ())) := by
  constructor
  · have ok : f.WellFormed (request true) :=
      ⟨List.nodup_nil,Function.injective_id,by simp [request],
        fun _ => ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j,trivial⟩⟩
    refine ⟨⟨rfl,ok,trivial⟩,⟨(),rfl,?_,?_,?_⟩,fun _ => ⟨(),rfl,trivial⟩⟩
    · cases u <;> rfl
    · intro d hd
      cases hd
    · intro j
      cases u <;> rfl
  · rintro ⟨w,ok⟩
    have auth0 : w.messages 0 = false := ok.1
    have claim1 : w.messages 0 = true := ok.2.2 (0 : Fin 1)
    exact Bool.noConfusion (auth0.symm.trans claim1)

end Sanity

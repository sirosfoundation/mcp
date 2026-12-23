import Audit.Sanity.UnitSample
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Installation

-- POS Th.knowledge
example : instance% (fun h : Th.knowledge => h s id 3 scale (programs (all _)) 0 0 0) := by
  refine ⟨qual,fun _ _ _ _ => ⟨⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩⟩,?_⟩
  simp only [Pi.zero_apply,zero_add]
  exact witnessFor w fun _ _ => ⟨trivial,fun _ _ => rfl,fun _ => trivial⟩

-- POS Th.openings
example : instance% (fun h : Th.openings => h s id 3 scale (programs (all _)) 0 0 0) := by
  refine ⟨qual,fun _ _ _ _ => ⟨⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩⟩,?_⟩
  simp only [Pi.zero_apply,zero_add]
  exact witnessFor (w,msg) fun _ _ => ⟨⟨trivial,fun _ _ => rfl,fun _ => trivial⟩,rfl⟩

def back : (start True).Extract Unit := fun _ _ => pure (some (w,msg))
theorem missZero : (start True).miss (wallet True) back = 0 := by
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  rintro ⟨a,t,l,r⟩ h ⟨_,hn⟩
  have eq := OracleComp.eq_of_mem_support_pure
    (((),(),fun _ => ()),((),(),()),[msg],some (w,msg)) (y := (a,t,l,r)) h
  cases eq
  exact hn ⟨_,rfl,⟨ok.2,rfl⟩,List.mem_singleton_self _⟩

-- POS Th.issue
example : instance% (fun h : Th.issue => h (start True) Unit 1 (wallet True) 3 scale (access fun _ => True) (access fun _ => True) 0 0 0) := by
  refine ⟨publicVectors,qual,⟨⟨trivial,trivial⟩,fun _ _ => ⟨⟨trivial,trivial⟩,trivial⟩⟩,back,trivial,trivial,?_⟩
  rw [missZero]
  refine ⟨le_of_eq ?_,zero_le⟩
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  rintro ⟨a,t,l⟩ h ⟨_,hn⟩
  have eq := OracleComp.eq_of_mem_support_pure
    (((),(),fun _ => ()),((),(),()),[msg]) (y := (a,t,l)) h
  cases eq
  exact hn ⟨(),List.mem_singleton_self _,(w,msg),⟨ok.2,rfl⟩,trivial⟩

-- POS Lem.vectorExplains
example : instance% (fun h : Lem.vectorExplains => h (start True) Unit 1 (wallet True)
    ((),(),fun _ => ()) ((),(),()) [msg]) :=
  ⟨publicVectors, fun _ => ⟨(w,msg),⟨ok.2,rfl⟩,List.mem_singleton_self _⟩,
    fun _ => ⟨(),List.mem_singleton_self _,(w,msg),⟨ok.2,rfl⟩,trivial⟩⟩
-- POS Lem.memberComplete
example : premises% (fun h : Lem.memberComplete => h s (fun _ => 0)) := by
  refine ⟨?_, trivial⟩
  intro i u x w _ _
  apply le_of_eq
  apply (OracleComp.prEvent_eq_zero_iff _ _).mpr
  intro z hz fail
  have he := OracleComp.eq_of_mem_support_pure ((),some false) (y := z) hz
  cases he
  exact fail ⟨false,rfl,trivial⟩

def nextRole : Attachment F :=
  ⟨F.member (0 : Fin 2),id,(),⟨Unit,Bool,pure (),fun _ _ _ _ => pure (some false),
    fun _ _ _ _ _ => True⟩⟩
def nextSim : nextRole.system.Simulator := ⟨pure (),fun _ _ _ => pure (some false)⟩
-- POS EditRule.instantiate
example : instance% (fun h : EditRule.instantiate =>
    h s () x w (sim false) nextRole () nextSim) :=
  ⟨ok,⟨Function.injective_id,trivial,trivial⟩,⟨law _,fun _ _ a => a⟩,
    ⟨fun _ => rfl,fun _ _ => ⟨by change possible c.setup (); simp [possible,c]; rfl,⟨trivial,fun _ => rfl⟩,law _,
      fun _ _ => ⟨rfl,rfl⟩⟩⟩,law _,law _⟩

-- POS Lem.coverage
example : instance% (fun h : Lem.coverage => h good good req inp inp) :=
  ⟨ok,ok,rfl,fun _ => rfl,dd _⟩

-- POS Lem.forwardLaw
example : instance% (fun h : Lem.forwardLaw => h (start True) Unit 1 (wallet True) back) := by
  exact law _

-- POS Lem.conversion
example : instance% (fun h : Lem.conversion => h s () x w) := by
  exact ⟨ok,fun _ _ => ⟨⟨trivial,by simp [coreInput,x,req],fun _ => rfl⟩,fun _ => ⟨trivial,fun _ => rfl⟩⟩⟩

-- POS Lem.assembly
example : instance% (fun h : Lem.assembly => h () () x msg cv fv) := by
  exact ⟨⟨trivial,by simp [coreInput,x,req],fun _ => rfl⟩,fun _ => ⟨trivial,fun _ => rfl⟩,
    fun _ _ => ⟨rfl,rfl⟩,Or.inl ⟨(w,msg),rfl,ok.2,rfl⟩⟩

-- POS Lem.agreement
example : instance% (fun h : Lem.agreement => h () req msg cv fv) := by
  exact ⟨fun _ _ => ⟨rfl,rfl⟩,Or.inl ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩,by
    simp [F,comparisons,List.ofFn_succ]; decide⟩

def plus : Extra c F.Context 1 1 := ⟨F.member (0 : Fin 2),(),id⟩
-- POS Lem.extendRecord
example : instance% (fun h : Lem.extendRecord => @h c Unit 1 1 F (auth True) plus () ()
    () x msg (w,msg) ⟨msg,msg,()⟩) := by
  exact ⟨⟨ok.2,rfl⟩,trivial,⟨Function.injective_id,trivial,trivial,fun _ => rfl⟩,
    Or.inl ⟨⟨ok.2,rfl⟩,trivial,trivial⟩⟩

-- POS Lem.project
example : instance% (fun h : Lem.project => h s id (pure ()) writer readers) := by
  exact ⟨law _, law _⟩

-- POS Lem.perfect
example : premises% (fun h : Lem.perfect => h s) := by
  classical
  refine ⟨?_,?_,trivial⟩ <;> intros <;> apply (OracleComp.prEvent_eq_zero_iff _ _).2 <;>
    intro z h <;> have he := OracleComp.eq_of_mem_support_pure ((),some false) (y := z) h <;>
    cases he <;> exact fun bad => bad ⟨false,rfl,trivial⟩

-- POS EditRule.sameFamily
example : instance% (fun h : EditRule.sameFamily => h good (side False)) := rfl
-- POS Lem.tapeProjection
example : instance% (fun h : Lem.tapeProjection => h s id (pure ()) writer) :=
  ⟨law _, law _⟩

-- POS Lem.visibleProjection
example : instance% (fun h : Lem.visibleProjection => h s) := visible

-- POS Lem.completeProjection
example : instance% (fun h : Lem.completeProjection => h s () x w 1 1) := by
  refine ⟨ok,fun _ _ _ _ _ _ _ => probOne _ _,fun _ _ _ _ _ _ => probOne _ _,?_,?_⟩
  · apply le_of_eq
    apply (OracleComp.prEvent_eq_zero_iff _ _).2
    exact fun _ _ bad => bad ⟨⟨trivial,by simp [coreInput,x,req],fun _ => rfl⟩,
      fun _ => ⟨trivial,fun _ => rfl⟩⟩
  · refine ⟨?_,?_,fun _ _ _ _ _ hv _ _ hr => ⟨ok.1,hv,hr⟩⟩
    · rw [one_mul, always _ (s.stages () x w).prepared (fun _ =>
        ⟨⟨trivial,by simp [coreInput,x,req],fun _ => rfl⟩,fun _ => ⟨trivial,fun _ => rfl⟩⟩)]
      exact probOne _ _
    · rw [one_mul]
      exact prEvent_mono _ _ _ (fun _ h => ⟨h.1,h.2.1⟩)
end Sanity

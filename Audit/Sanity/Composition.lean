import Audit.Sanity.UnitSample
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Installation

-- POS Th.knowledge
example : instance% (fun h : Th.knowledge => h s id 3 (fun _ => classes True) (fun _ => all _) 0 0 0) := by
  refine ⟨qual,fun _ _ _ _ => ⟨⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩⟩,?_⟩
  rw [zero_add,zero_add]
  exact witnessFor w fun _ _ => ⟨trivial,fun _ _ => rfl,fun _ => trivial⟩

-- POS Th.openings
example : instance% (fun h : Th.openings => h s id 3 (fun _ => classes True) (fun _ => all _) 0 0 0) := by
  refine ⟨qual,fun _ _ _ _ => ⟨⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩⟩,?_⟩
  rw [zero_add,zero_add]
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
example : instance% (fun h : Th.issue => h (start True) Unit 1 (wallet True) 3 (fun _ => classes True) (fun _ => True) (fun _ => True) 0 0 0) := by
  refine ⟨publicVectors,qual,⟨⟨trivial,trivial⟩,fun _ _ => ⟨⟨trivial,trivial⟩,trivial⟩⟩,back,trivial,trivial,?_⟩
  rw [missZero]
  refine ⟨le_of_eq ?_,zero_le⟩
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  rintro ⟨a,t,l⟩ h ⟨_,hn⟩
  have eq := OracleComp.eq_of_mem_support_pure
    (((),(),fun _ => ()),((),(),()),[msg]) (y := (a,t,l)) h
  cases eq
  exact hn ⟨(w,msg),⟨ok.2,rfl⟩,List.mem_singleton_self _⟩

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
  · exact fun _ _ _ => ⟨probOne _ _,fun _ _ hv =>
      ⟨probOne _ _,fun _ _ hr => ⟨ok.1,hv,hr⟩⟩⟩
end Sanity

import Audit.Sanity.UnitSample
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity.Bridge
open Model.Converter Model.Installation

def d : Converter good good := fun _ _ _ _ i _ π _ => (i,π)
theorem pass : preserves good good d id id :=
  fun _ _ _ _ _ _ _ _ a b _ => ⟨a,b⟩

def narrow : (s.coreTrial id).Rules :=
  ⟨fun _ _ _ => True, fun _ _ _ r => r = (fun _ _ => pure (some cv))⟩
theorem core : (s.coreTrial id).Knowledge narrow 0 := by
  intro T t p _
  refine ⟨fun _ _ => pure (some cv),rfl,le_of_eq ?_⟩
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  rintro ⟨a,y,r⟩ h ⟨_,hn⟩
  simp [Challenge.run] at h
  exact hn ⟨cv, by grind, trivial, fun _ _ => rfl, fun _ => rfl⟩
theorem opened : (s.openedTrial id).Knowledge (all _) 0 :=
  witnessFor (w,msg) fun _ _ => ⟨⟨trivial,fun _ _ => rfl,fun _ => trivial⟩,rfl⟩
theorem adm {T} (t : Law T) (p : s.Writer T) :
    closed good good d id id t p narrow (all _) (fun _ => True) (fun _ => True) := by
  refine ⟨trivial,?_⟩
  rintro e he
  change e = fun _ _ => pure (some cv) at he
  subst e
  exact ⟨⟨Unit,pure (),fun _ _ _ => some cv⟩,fun _ _ => law _,trivial,
    fun _ _ => ⟨trivial,trivial⟩⟩

-- POS Lem.bridgeKnowledge
example : premises% (fun h : Lem.bridgeKnowledge =>
    h good good d id id narrow (all _) (all _) (fun _ => True) 0 0 0) :=
  ⟨pass,core,opened,noCollision,fun _ _ _ _ => adm _ _,trivial⟩

-- POS Lem.bridgeIssue
example : premises% (fun h : Lem.bridgeIssue =>
    h good good d id (start True) Unit 1 (wallet True) narrow (all _)
      (fun _ => True) (fun _ => True) (fun _ => True) 0 0 0) := by
  have hh := adm ((start True).marginal (wallet True)) ((start True).writer (wallet True))
  refine ⟨publicVectors,pass,core,opened,noCollision,⟨hh.1,?_⟩,trivial⟩
  intro e he
  obtain ⟨i,hi,hy,_⟩ := hh.2 e he
  exact ⟨i,hi,hy,fun _ _ => ⟨trivial,trivial,trivial⟩⟩
end Sanity.Bridge

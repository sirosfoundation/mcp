import CredProofs.Model.AdditionExample
import CredProofs.Lemmas.Probability.Separated

/- Review test for 97d6d51d. A fixed honest member bound on supported inputs
   can be strictly weaker than the local premise in Consequences.lean. -/
namespace CredProofs.ReviewDomain
open OracleComp OracleSpec Primitives Model Model.Examples Model.Examples.More
open Lemmas.Probability

def output (b : Bool) : Option Unit := if b then some () else none

def member : Addition f where
  rule := {
    arity := 1
    Input := Bool
    Auxiliary := Unit
    supported := fun _ b _ => b = true
    holds := fun _ _ m _ => (m 0).2 = true }
  system := {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove := fun _ _ x _ => pure (output x.argument)
    check := fun _ _ _ _ _ => True }

def sim : member.system.Simulator := ⟨pure (),fun _ _ _ => pure (some ())⟩

abbrev X := member.native.LocalInput (0 : Fin 1)
abbrev W := member.native.LocalWitness (0 : Fin 1)
def input (u : c.Parameter) (b : Bool) : X :=
  ⟨id,fun _ => c.commit u (true,true) (),b,(),fun _ => c.commit u (true,true) ()⟩
def witness : W := ⟨fun _ => (true,true),fun _ => (),()⟩

theorem on_supported (u : c.Parameter) (x : X) (w : W)
    (ok : member.rule.supported x.indices x.argument x.context) :
    member.system.failure () u x w = 0 ∧
    distance (member.system.real u x w) (member.system.simulated sim u x) = 0 := by
  classical
  change x.argument = true at ok
  have real : member.system.real u x w = pure ((),some ()) := by
    simp only [System.real,member,pure_bind]
    rw [ok]
    rfl
  constructor
  · unfold System.failure
    rw [real]
    unfold probability
    erw [prEvent_pure]
    simp [System.accepts,succeeds,member]
  · rw [real]
    have other : member.system.simulated sim u x = pure ((),some ()) := by
      simp only [System.simulated,sim,pure_bind]
      rfl
    rw [other]
    exact Distance.distance_self _

theorem supported_case_exists (u : c.Parameter) :
    let x := input u true
    member.rule.supported x.indices x.argument x.context ∧
    member.native.localRelation u (0 : Fin 1) x witness :=
  ⟨rfl,rfl,fun _ => rfl⟩

theorem off_domain (u : c.Parameter) :
    let x := input u false
    ¬ member.rule.supported x.indices x.argument x.context ∧
    member.native.localRelation u (0 : Fin 1) x witness ∧
    member.system.failure () u x witness = 1 ∧
    distance (member.system.real u x witness) (member.system.simulated sim u x) = 1 := by
  classical
  have real : member.system.real u (input u false) witness = pure ((),none) := by
    simp only [System.real,member,pure_bind]
    rfl
  have other : member.system.simulated sim u (input u false) = pure ((),some ()) := by
    simp only [System.simulated,sim,pure_bind]
    rfl
  refine ⟨Bool.false_ne_true,⟨rfl,fun _ => rfl⟩,?_,?_⟩
  · unfold System.failure
    rw [real]
    unfold probability
    erw [prEvent_pure]
    simp [System.accepts,succeeds,member]
  · rw [real,other]
    refine Separated.extreme _ _ (fun z => z.2 = none) ?_ ?_
    · unfold probability
      erw [prEvent_pure]
      simp
    · unfold probability
      erw [prEvent_pure]
      simp

end CredProofs.ReviewDomain

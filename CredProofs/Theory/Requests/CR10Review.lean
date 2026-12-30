import CredProofs.Theory.Append.All

/- §§IV.E and VI.D. Named checks of the earlier verifier, projection classes and a numerical bound. -/
namespace CredProofs.CR10Review
open Model Model.Installation Primitives Theory.Append
open Model.Examples Model.Examples.More

-- Check the old whole verifier on both packets whose old outcome is implicit in S12.
theorem earlierAccepts (h : enlarged.Parameters) :
    let z := submit (true,true) h ()
    (old.openedTrial id).accepts (d.keepSetup old h) (d.keepSubmission old z) ∧
    (old.openedTrial id).valid (d.keepSetup old h) (d.keepSubmission old z)
      (evidence (true,true)) := by
  refine ⟨(Projection.appendAcceptanceProjection d old id h _ (Finite.survive h).1).1, ?_⟩
  refine ⟨⟨rfl,?_,fun _ => rfl⟩,rfl⟩
  intro x hx
  cases hx

theorem earlierRejects (h : enlarged.Parameters) :
    ¬ (old.openedTrial id).accepts (d.keepSetup old h)
      (d.keepSubmission old (submit (false,true) h ())) := by
  rintro ⟨_,⟨_,_,ok⟩,_⟩
  have eq := congrArg Prod.fst (Finite.decode h.1 (false,true))
  exact Bool.noConfusion (eq.symm.trans ok.1)

-- Explicitly instantiate admission and block closure for one common unrestricted case.
def free : enlarged.Classes id := ⟨unrestricted _,unrestricted _,fun _ => True⟩
theorem unrestrictedSeparation (ε : Cost) (lt : ε < 1) :
    (enlarged.openedTrial id).Knowledge (unrestricted _) 0 ∧
    ¬ (d.family.game (d.members old.members)).Knowledge free.family ε ∧
    ¬ (f.game old.members).Knowledge (unrestricted _) ε := by
  obtain ⟨_,_,_,good,_,_,_,_,_,no⟩ := Separation.appendSeparation
  obtain ⟨p,q⟩ := no free (unrestricted _) (unrestricted _) ε lt ⟨trivial,trivial⟩
  exact ⟨good,p,q (fun _ _ _ _ => ⟨fun i => by fin_cases i <;> trivial, fun _ _ => trivial⟩)⟩

-- Use a supplied old numerical bound for the actual projected wallet.
theorem loggedWithPriorBound {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (d : Addition f)
    (g : Early s) (T : Type) (cap : Nat) (w : (d.issued g).Wallet T cap)
    (oldPermit : g.Extract (d.system.Parameter × T) → Prop)
    (permit : (d.issued g).Extract T → Prop) (E : g.Extract (d.system.Parameter × T))
    (z : d.star.Rules) (binding : c.Client → Prop) (e B U : Cost)
    (pub : g.publicVectors) (allowed : oldPermit E)
    (prior : g.miss (d.projectWallet g w) E ≤ U)
    (closed : ∀ l, oldPermit l → d.issueClosed g w l z binding permit)
    (localBound : d.star.Knowledge z e) (bind : c.Binding binding B) :
    ∃ R, permit R ∧ (d.issued g).unsupported w ≤ (d.issued g).miss w R ∧
      (d.issued g).miss w R ≤ U + e + B := by
  obtain ⟨R,ok,sub,bound⟩ := Logged.appendIssuedRecovery d g T cap w oldPermit
    permit E z binding e B pub allowed closed localBound bind
  exact ⟨R,ok,sub,bound.trans (add_le_add (add_le_add prior le_rfl) le_rfl)⟩
end CredProofs.CR10Review

import Audit.Sanity.Issuers
open CredProofs CredProofs.Model CredProofs.Primitives CredProofs.Schemes
namespace Sanity.RosterTest
open Sanity.Draw (K)
noncomputable section
set_option maxHeartbeats 1300000

def oracle : Oracle (Fin 4) Bool := ⟨inferInstance,pure true⟩
def s : Service oracle := ⟨2,Bool,Bool,Unit,Bool,Unit,Unit,fun b => pure (b,()),
  fun _ => true,fun b => pure (some b),fun _ _ _ _ t => pure ((),t)⟩
def port : Multiple.Port s Unit := ⟨1,Unit,pure (),id,fun _ => id,fun _ => id⟩
def live : Multiple.Access s := ⟨s.admitted,s.issue,s.display⟩
def budget : Counts := ⟨0,2,1,1,1,0⟩
abbrev State := Multiple.State s port
abbrev Answer := Multiple.Answer s port
def start := Multiple.start s port
def step := Multiple.step s port live budget (fun _ _ => false) none
def idx : Fin port.holders := (0 : Fin 1)

/- Reject, try again with no remaining verification credit, then read a
   previously touched key. The only verification answer was a single bit. -/
def verifyTrace := do
  let (a,t) ← step start (.verify ())
  let (b,u) ← step t (.verify ())
  let (c,v) ← step u (.read 2)
  return (a,b,c,v.checks,v.journal.reads,List.ofFn v.journal.table)

example : verifyTrace = pure ((.verified false : Answer),(.unavailable : Answer),
    (.word true : Answer),1,1,[some true,some true,some true,some true]) := by rfl

/- Registration, two enrollments, atomic release and a cached repeat.
   The controller sees the holder secret only at release. -/
def roster (credit : Nat) := do
  let run := Multiple.step s port live {budget with corrupt := credit} (fun _ _ => false) none
  let (p,a) ← run start (.register idx)
  let (e,b) ← run a (.enroll idx (0 : Fin 2) true)
  let (f,c) ← run b (.enroll idx (1 : Fin 2) false)
  let (u,d) ← run c (.corrupt idx)
  let (v,t) ← run d (.corrupt idx)
  return (p,e,f,u,v,t.journal.corrupt,t.journal.calls,t.journal.entitled)

def both : Answer := .released () [((1:Fin 2),false,false),((0:Fin 2),true,true)]
example : roster 2 = pure ((.registered () : Answer),(.enrolled true : Answer),
    (.enrolled true : Answer),both,both,2,2,[true,false]) := by rfl
example : roster 1 = pure ((.registered () : Answer),(.enrolled true : Answer),
    (.enrolled true : Answer),(.unavailable : Answer),(.unavailable : Answer),
    0,2,([] : List Bool)) := by rfl

/- Real keyed report. Having the right vector and the right holder on
   two different rows does not cancel the fresh-pair event. -/
def values : Fin 6 → K := fun _ => 1
def report : Residuals.Returned K K :=
  ⟨some (.inl ⟨1,0,1,values,fun _ => (1,0)⟩),[],none⟩
def registration : Provider Kˣ K (K × (Fin 6 → K)) (Residuals.Returned K K) (K × K) Unit :=
  .sharp id Draw.fieldDraw 2 1 0 (fun _ => 0) 1 1 id id id

example : registration.fits Profile.multiple :=
  ⟨Or.inr rfl,Function.bijective_id,Draw.equalAtoms,by decide,by decide,one_ne_zero,one_ne_zero,
    Function.injective_id⟩

example : registration.tests 1 [(1,fun _ => 0),(2,values)] report 0 := by
  refine ⟨⟨1,0,1,values,fun _ => (1,0)⟩,rfl,one_ne_zero,by decide,?_,?_⟩
  · simp [Keyed.numerator]
  · simp
    exact ⟨fun h => (one_ne_zero (α := K)) (congrFun h 0),by decide⟩

example : ¬registration.tests 1 [(1,values)] report 0 := by
  rintro ⟨v,hv,_,_,_,hn⟩
  cases hv
  exact hn (by simp)

end
end Sanity.RosterTest

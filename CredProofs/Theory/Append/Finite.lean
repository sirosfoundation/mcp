import CredProofs.Theory.Append.Knowledge
import CredProofs.Theory.Reuse.Separation

/-! §VI.D. A deliberately defective retained predicate accepts present proofs.
The authentication rule enforces its first bit. The added predicate genuinely
restricts the second bit of the same single attribute. -/
namespace CredProofs.Theory.Append.Finite
open OracleComp Model Model.Installation Primitives
open Model.Examples Model.Examples.More
open Reuse.Separation (read_back undo)

def inverse (u : Bool) (x : Bool × Bool) : Bool × Bool := (u ^^ x.1,x.2)

theorem decode (u : Bool) (m : Bool × Bool) :
    inverse u (c.commit u m ()) = m :=
  Prod.ext (undo u m.1) rfl

theorem open_word (u : Bool) (x : Bool × Bool) :
    x = c.commit u (inverse u x) () :=
  Prod.ext (undo u x.1).symm rfl

theorem perfect : c.Binding (fun _ => True) 0 := by
  intro client _
  apply le_of_eq
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro z _ ⟨v,_,ne,eq⟩
  apply ne
  exact (decode z.1 v.1.1).symm.trans ((congrArg (inverse z.1) eq).trans (decode z.1 v.2.1))

theorem old_zero : (old.openedTrial id).Knowledge (unrestricted _) 0 := by
  apply read_back (old.openedTrial id) (fun h z =>
    evidence (inverse h.1 (z.2.1 0)))
  rintro h z ⟨_,⟨_,_,ok⟩,_⟩
  refine ⟨⟨ok.1,ok.2.1,fun _ => ok.1⟩,?_⟩
  funext i
  exact ok.2.2 i

theorem star_zero : d.star.Knowledge (unrestricted _) 0 := by
  apply read_back d.star (fun _ z =>
    ⟨fun j => inverse z.1 (z.2.1.chosen j),fun _ => (),()⟩)
  rintro _ z ⟨_,_,_,ok⟩
  exact ⟨ok,fun j => open_word z.1 (z.2.1.chosen j)⟩

theorem installed_zero : (enlarged.openedTrial id).Knowledge (unrestricted _) 0 := by
  have cl : d.closed old id (unrestricted _) (unrestricted _) (unrestricted _) (fun _ => True) :=
    fun _ _ _ _ => ⟨trivial,trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  have ok := Knowledge.appendOpenedKnowledge d old id _ _ _ _ 0 0 0 old_zero star_zero perfect cl
  simpa only [add_zero] using ok

theorem form : d.family.WellFormed request := by
  refine ⟨List.nodup_nil,Function.injective_id,?_,?_⟩
  · intro j h
    cases h
  · intro i
    change Fin 2 at i
    fin_cases i <;> exact ⟨fun (j k : Fin 1) _ => Subsingleton.elim j k,trivial⟩

theorem core_yes (h : enlarged.Parameters) (b : Bool) :
    old.core.accepts true h.2.1 h.1
      (coreInput (true,d.prior request) (fun _ => c.commit h.1 (true,b) ())) (some ()) := by
  refine ⟨(),rfl,?_,?_,?_⟩
  · exact congrArg Prod.fst (decode h.1 (true,b))
  · intro _ hd
    cases hd
  · intro _
    exact open_word h.1 (c.commit h.1 (true,b) ())

theorem survive (h : enlarged.Parameters) :
    let good := submit (true,true) h ()
    (enlarged.openedTrial id).accepts h good ∧
    (enlarged.openedTrial id).valid h good (d.extend (evidence (true,true))
      ⟨fun _ => (true,true),fun _ => (),()⟩) := by
  refine ⟨⟨⟨rfl,form,trivial⟩,core_yes h true,?_⟩,⟨rfl,?_,?_⟩,rfl⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨(),rfl,rfl⟩
    · exact ⟨true,rfl,trivial⟩
  · intro _ hd
    cases hd
  · intro i
    change Fin 2 at i
    fin_cases i <;> rfl

theorem strict (h : enlarged.Parameters) :
    let lost := submit (true,false) h ()
    let prev := d.keepSubmission old lost
    (old.openedTrial id).accepts (d.keepSetup old h) prev ∧
    (old.openedTrial id).valid (d.keepSetup old h) prev (evidence (true,false)) ∧
    ¬ (enlarged.openedTrial id).accepts h lost ∧
    ¬ ∃ w, (enlarged.openedTrial id).valid h lost w := by
  refine ⟨⟨⟨rfl,Projection.form d form,trivial⟩,core_yes h false,fun _ =>
    ⟨true,rfl,trivial⟩⟩,⟨⟨rfl,?_,fun _ => rfl⟩,rfl⟩,?_,?_⟩
  · intro _ hd
    cases hd
  · intro yes
    obtain ⟨_,_,bad⟩ := yes.2.2 0
    exact Bool.noConfusion (show false = true from bad)
  · rintro ⟨w,ok,eq⟩
    have same : false = (w.1.messages 0).2 := congrArg Prod.snd (congrFun eq 0)
    exact Bool.noConfusion (same.trans (ok.2.2 0))

theorem refused (h : enlarged.Parameters) :
    ¬ (enlarged.openedTrial id).accepts h (submit (false,true) h ()) := by
  rintro ⟨_,⟨_,_,ok⟩,_⟩
  have eq := congrArg Prod.fst (decode h.1 (false,true))
  exact Bool.noConfusion (eq.symm.trans ok.1)

end CredProofs.Theory.Append.Finite

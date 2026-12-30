import CredProofs.Theory.Append.Finite

/-! §VI.D. Both projected suite writers fail for every reader even if only
the projection of one specific presentation writer must be admitted. -/
namespace CredProofs.Theory.Append.Separation
open OracleComp Model Model.Installation Primitives
open Model.Examples Model.Examples.More

abbrev game := d.family.game (d.members old.members)
abbrev earlier := f.game old.members

theorem impossible (u : Bool) (x : c.Message)
    (yes : x.1 = true) (opened : c.commit u (false,true) () = c.commit u x ()) : False := by
  have eq := (Finite.decode u (false,true)).symm.trans
    ((congrArg (Finite.inverse u) opened).trans (Finite.decode u x))
  exact Bool.noConfusion ((congrArg Prod.fst eq).trans yes)

theorem projected_failure (h : game.Public)
    (v : old.core.Parameter × Unit) :
    game.accepts h (projected h v) ∧ ¬ ∃ x, game.valid h (projected h v) x := by
  refine ⟨⟨rfl,Finite.form,?_⟩,?_⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨(),rfl,rfl⟩
    · exact ⟨true,rfl,trivial⟩
  · rintro ⟨x,ok⟩
    have oldOK := ok (1 : Fin 2)
    exact impossible h.1 _ oldOK.1 (oldOK.2 (0 : Fin 1))

theorem retained_failure (h : earlier.Public)
    (v : d.system.Parameter × old.core.Parameter × Unit) :
    earlier.accepts h (retained h v) ∧ ¬ ∃ x, earlier.valid h (retained h v) x := by
  refine ⟨⟨rfl,Projection.form d Finite.form,fun _ => ⟨true,rfl,trivial⟩⟩,?_⟩
  rintro ⟨x,ok⟩
  have oldOK := ok (0 : Fin 1)
  exact impossible h.1 _ oldOK.1 (oldOK.2 (0 : Fin 1))

theorem always_miss (g : Challenge) {T : Type} (p : g.Writer T) (t : Law T)
    (bad : ∀ h v, g.accepts h (p h v) ∧ ¬ ∃ x, g.valid h (p h v) x)
    (r : g.Reader T) : g.miss t p r = 1 := by
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz
  simp only [Challenge.run,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,v,_,_,_,rfl⟩ := hz
  exact ⟨(bad h v).1,fun ⟨x,_,valid⟩ => (bad h v).2 ⟨x,valid⟩⟩

theorem projected_one (r : game.Reader (old.core.Parameter × Unit)) :
    game.miss tape projected r = 1 :=
  always_miss game projected tape projected_failure r

theorem retained_one (r : earlier.Reader (d.system.Parameter × old.core.Parameter × Unit)) :
    earlier.miss saved retained r = 1 :=
  always_miss earlier retained saved retained_failure r

theorem appendSeparation : Paper.Append.appendSeparation := by
  refine ⟨Finite.perfect,Finite.old_zero,Finite.star_zero,Finite.installed_zero,
    Finite.survive,Finite.strict,Finite.refused,projected_one,retained_one,?_⟩
  intro bs b z ε small eligible
  constructor
  · intro sound
    obtain ⟨r,_,bound⟩ := sound _ _ _ eligible.2
    exact (not_le_of_gt small) ((projected_one r).symm.le.trans bound)
  · intro closed sound
    have incl := (closed _ _ _ eligible.2).1 0
    obtain ⟨r,_,bound⟩ := sound _ saved retained incl
    exact (not_le_of_gt small) ((retained_one r).symm.le.trans bound)

end CredProofs.Theory.Append.Separation

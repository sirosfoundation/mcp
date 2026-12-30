import CredProofs.Theory.Append.Honest
import CredProofs.Theory.Append.Knowledge
import CredProofs.Theory.Composition.Attachment

/-! §IV.E. Consequences on the actual extended installation. Each property
has its own domain and inputs. No simultaneous security assumption is used. -/
namespace CredProofs.Theory.Append.Consequences
open OracleComp Model Model.Installation Primitives
open Lemmas.Probability.Distance Composition.Attachment

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)

/-- The completeness transfer uses only an old failure bound and the new local
failure bound. Neither dummy field of the edit is used for simulation. -/
theorem reliable (F δ : Cost) (hf : F ≤ 1) (hd : δ ≤ 1) (old : s.Reliable F)
    (extra : ∀ u x v, possible c.setup u →
      d.native.localRelation u (0 : Fin 1) x v → d.system.failure () u x v ≤ δ) :
    (d.install s).Reliable (F + (1 - F) * δ) := by
  intro k x w ok
  let y := (x.1,d.prior x.2)
  let p := d.atRequest x.2
  let b : s.Simulator := ⟨s.setup,fun h z => s.present h z (d.before w)⟩
  let l : d.system.Simulator := ⟨d.system.setup,fun _ _ _ => pure none⟩
  let e := p.edit s k y (d.before w) b (w.auxiliary 0) l
  let z := p.added s k y (d.before w) b (w.auxiliary 0) l
  obtain ⟨prev,added,iff,real,_⟩ := Honest.appendHonestCorrespondence d s k x w b l ok
  obtain ⟨covered,wire,display,_⟩ := attachment_preserves_retained_laws s k y
    (d.before w) b p (w.auxiliary 0) l prev added
  have bound := (failure_le_old_add_survival_mul_extra e z F δ hf hd covered
    (old k y _ prev) wire (fun u i v hu hv => extra u i v hu hv)).2
  have law : (d.install s).real x w =ᵈ d.joinView s <$> e.extended :=
    (show _ =ᵈ _ from real).trans ((show _ =ᵈ _ from display).symm.map _)
  refine le_trans (le_of_eq ?_) bound
  unfold Installation.failure Edit.failure probability
  erw [law.prEvent_eq,prEvent_map]
  exact prEvent_congr _ _ _ fun v => not_congr (iff v)

/-- One admissible public simulator for every eligible input, with no
credential argument and no privacy assumption on the retained predicates. -/
theorem accurate (permit : (d.install s).Simulator → Prop)
    (b : s.Simulator) (l : d.system.Simulator) (ε δ : Cost)
    (eligible : permit (d.simulator s b l)) (old : s.Accurate b ε)
    (extra : ∀ u x v, possible c.setup u → d.native.localRelation u (0 : Fin 1) x v →
      distance (d.system.real u x v) (d.system.simulated l u x) ≤ δ) :
    ∃ B, permit B ∧ (d.install s).Accurate B (ε + δ) := by
  refine ⟨d.simulator s b l,eligible,?_⟩
  intro k x w ok
  let y := (x.1,d.prior x.2)
  let p := d.atRequest x.2
  let e := p.edit s k y (d.before w) b (w.auxiliary 0) l
  let z := p.added s k y (d.before w) b (w.auxiliary 0) l
  obtain ⟨prev,added,_,real,sim⟩ := Honest.appendHonestCorrespondence d s k x w b l ok
  obtain ⟨covered,wire,display,append⟩ := attachment_preserves_retained_laws s k y
    (d.before w) b p (w.auxiliary 0) l prev added
  have law : (d.install s).real x w =ᵈ d.joinView s <$> e.extended :=
    (show _ =ᵈ _ from real).trans ((show _ =ᵈ _ from display).symm.map _)
  have tail : sameLaw (p.simulate s y b l) ((e.drop <$> e.simulated) >>= e.rebuild) := by
    change sameLaw _ ((id <$> e.simulated) >>= e.rebuild)
    rw [id_map]
    exact append
  obtain ⟨_,_,_,bound⟩ := exists_admissible_simulator_for_extension e z (p.simulate s y b l)
    (fun k => k = fun x => e.rebuild (e.drop x)) ε δ covered.1 (old k y _ prev) wire
    (fun u i v hu hv => extra u i v hu hv) tail rfl
  exact (distance_congr law sim).trans_le ((distance_map _ _ _).trans bound)

/-- Dropping the recovered openings preserves the bound if the reduced
output program is admitted. No new extraction assumption is required. -/
theorem forget_openings (key : I → a.Key) (b : (s.openedTrial key).Rules)
    (q : (s.trial key).Rules) (ε : Cost) (given : (s.openedTrial key).Knowledge b ε)
    (cl : ∀ T t p, q.writer T t p → b.writer T t p ∧ ∀ e, b.reader T t p e →
      q.reader T t p (fun h v => Option.map Prod.fst <$> e h v)) :
    (s.trial key).Knowledge q ε := by
  intro T t p allowed
  obtain ⟨admissible,ok⟩ := cl T t p allowed
  obtain ⟨e,good,bound⟩ := given T t p admissible
  let r : (s.trial key).Reader T := fun h v => Option.map Prod.fst <$> e h v
  refine ⟨r,ok e good,le_trans ?_ bound⟩
  have eq : (s.trial key).run t p r =
      (fun z => (z.1,z.2.1,z.2.2.map Prod.fst)) <$> (s.openedTrial key).run t p e := by
    let e' : s.Parameters → T → Law (Option (Evidence f a)) := e
    let p' : s.Parameters → T → s.Submission := p
    change (do let h ← s.setup
               let v ← t
               return (h,p' h v,← Option.map Prod.fst <$> e' h v)) =
      (fun z => (z.1,z.2.1,z.2.2.map Prod.fst)) <$> (do
        let h ← s.setup
        let v ← t
        return (h,p' h v,← e' h v))
    simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  unfold Challenge.miss probability
  erw [eq,prEvent_map]
  refine prEvent_mono _ _ _ fun z miss => ⟨miss.1,?_⟩
  rintro ⟨w,hw,valid⟩
  exact miss.2 ⟨w.1,congrArg (Option.map Prod.fst) hw,valid.1⟩

end CredProofs.Theory.Append.Consequences

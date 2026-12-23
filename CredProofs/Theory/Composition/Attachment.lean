import CredProofs.Paper.Generic.Edits
import CredProofs.Theory.Composition.Reconstruction
import CredProofs.Lemmas.Probability.Bind

/-! §IV.E. Condition the added failure on retained success. Extend the simulator on every outcome. -/
namespace CredProofs.Theory.Composition.Attachment
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance
private theorem factor {U B : Type} (p : ProbComp U) (f : U → ProbComp B)
    (test pass : B → Prop) (δ : ℝ≥0∞)
    (bound : ∀ x ∈ support p, Pr{let t ← f x}[test t] ≤ Pr{let t ← f x}[pass t] * δ) :
    Pr{let t ← p >>= f}[test t] ≤ Pr{let t ← p >>= f}[pass t] * δ := by
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [mul_assoc]
  by_cases hx : x ∈ support p
  · exact mul_le_mul' le_rfl (bound x hx)
  · have zero := not_not.mp (mt (mem_support_iff_prEvent_ne_zero p x).mpr hx)
    simp only [zero,zero_mul,le_refl]

private theorem affine (a δ : ℝ≥0∞) (ha : a ≤ 1) (hδ : δ ≤ 1) :
    a + (1 - a) * δ = a * (1 - δ) + δ := by
  have E : a * (1 - δ) + a * δ = a := by rw [← mul_add,tsub_add_cancel_of_le hδ,mul_one]
  have H : a * δ + (1 - a) * δ = δ := by rw [← add_mul,add_tsub_cancel_of_le ha,one_mul]
  exact (congrArg (fun x => x + (1 - a) * δ) E.symm).trans
    ((add_assoc _ _ _).trans (congrArg (fun x => a * (1 - δ) + x) H))

variable (d : Edit) (z : Added d) {δ : Cost}

theorem additional_failure (wire : z.wired) (ok : z.complete δ) : d.addedFailure δ := by
  intro t ht y hy _
  obtain ⟨hu,valid,law,seen⟩ := wire.2 t ht
  have eq := (seen y hy).2
  unfold probability
  rw [eq]
  exact ((show _ =ᵈ _ from law).prEvent_eq _).trans_le (ok _ _ _ hu valid)

theorem additional_privacy (wire : z.wired) (ok : z.accurate δ) : d.addedPrivacy δ := by
  intro t ht y hy
  obtain ⟨hu,valid,law,seen⟩ := wire.2 t ht
  rw [wire.1 y,(seen y hy).1]
  exact (distance_congr law EvalDistEq.rfl).trans_le (ok _ _ _ hu valid)

theorem retained (cover : d.covered) :
    Prod.fst <$> d.extended =ᵈ d.drop <$> d.real := by
  refine EvalDistEq.trans ?_ cover
  simp only [Edit.extended,map_bind,map_pure]
  refine EvalDistEq.bind_right d.draw fun t => ?_
  apply EvalDistEq.trans _ (show (d.retain t >>= pure) =ᵈ d.retain t by rw [bind_pure])
  exact EvalDistEq.bind_right _ fun y => EvalDistEq.bind_const _ _

theorem retained_failure (r : d.restriction) :
    probability d.extended (fun z => ¬ d.passes z.1) ≤
      probability d.real (fun x => ¬ d.oldAccept x) := by
  have law := (retained d r.1).prEvent_eq fun y => ¬ d.passes y
  rw [prEvent_map,prEvent_map] at law
  exact law.trans_le (prEvent_mono_of_support _ _ _ fun x hx fail ok => fail (r.2 x hx ok))

theorem conditional (ok : d.addedFailure δ) :
    d.failure ≤ probability d.extended (fun z => ¬ d.passes z.1) +
      (1 - probability d.extended (fun z => ¬ d.passes z.1)) * δ := by
  unfold Edit.failure probability
  rw [← prEvent_not_eq_one_sub]
  simp only [not_not]
  refine (prEvent_mono _ _ (fun z => ¬ d.passes z.1 ∨ (d.passes z.1 ∧ ¬ d.check z.1 z.2))
    (fun z h => or_iff_not_imp_left.mpr fun k =>
      ⟨not_not.mp k, fun yes => h ⟨not_not.mp k,yes⟩⟩)).trans ?_
  refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
  refine factor d.draw _ _ _ δ fun t ht => ?_
  refine factor (d.retain t) _ _ _ δ fun y hy => ?_
  have eq : (do let ans ← d.attach t; pure (y,ans)) = Prod.mk y <$> d.attach t := by
    simp only [map_eq_bind_pure_comp,Function.comp_def]
  rw [eq,prEvent_map,prEvent_map]
  by_cases pass : d.passes y
  · have one : Pr{let _ ← d.attach t}[True] = 1 := by
      rw [← not_false_eq_true,prEvent_not_eq_one_sub,prEvent_false,tsub_zero]
    simp only [pass,true_and,one,one_mul]
    exact ok t ht y hy pass
  · simp only [pass,false_and,prEvent_false,zero_mul,le_refl]

theorem grow {p q : Cost} (h : p ≤ q) (hq : q ≤ 1) (hd : δ ≤ 1) :
    p + (1 - p) * δ ≤ q + (1 - q) * δ := by
  rw [affine _ _ (h.trans hq) hd,affine _ _ hq hd]
  exact add_le_add (mul_le_mul' h le_rfl) le_rfl

theorem failure_le_old_add_survival_mul_extra : Paper.EditRule.attachFailure := by
  intro d z F δ hf hd r old wire ok
  have h := (conditional d (additional_failure d z wire ok)).trans
    (grow (retained_failure d r) (old.trans hf) hd)
  exact ⟨h,h.trans (grow old hf hd)⟩

theorem hybrid (cover : d.covered) (ok : d.addedPrivacy δ) :
    distance d.extended ((d.drop <$> d.real) >>= d.rebuild) ≤ δ := by
  have law := (show _ =ᵈ _ from cover).bind_left d.rebuild
  apply (distance_congr EvalDistEq.rfl law.symm).trans_le
  rw [bind_assoc]
  refine distance_bind_le_on_support d.draw _ _ fun t ht => ?_
  refine distance_bind_le_on_support (d.retain t) _ _ fun y hy => ?_
  simpa only [Edit.rebuild,map_eq_bind_pure_comp,Function.comp_def] using
    (distance_map (Prod.mk y) _ _).trans (ok t ht y hy)

theorem exists_admissible_simulator_for_extension : Paper.EditRule.attachPrivacy := by
  intro d z target eligible ε δ cover old wire ok law admitSim
  refine ⟨_,admitSim,?_,?_⟩
  · rw [bind_map_left] at law
    exact law
  · have err := Reconstruction.distance_le_retained_add_reconstruction_errors
      (d.drop <$> d.real) (d.drop <$> d.simulated) d.extended target d.rebuild δ 0
      (hybrid d cover (additional_privacy d z wire ok))
      (by rw [distance_congr law EvalDistEq.rfl,distance_self])
    rw [add_zero] at err
    exact err.trans (add_le_add ((distance_map _ _ _).trans old) le_rfl)


section Existing

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L}
  (s : Installation f a) (k : a.Key) (x : Statement f I) (w : Witness f a)
  (b : s.Simulator) (p : Model.Attachment f) (v : p.predicate.Auxiliary)
  (h : p.system.Simulator)

theorem setup_after_tape {V : Type} (out : s.Parameters → (Fin N → c.Coin) → Law V) :
    (do
      let u ← c.setup
      let ρ ← c.tape N
      out (u,← s.core.setup,← f.setup s.members) ρ) =ᵈ (do
      let pp ← s.setup
      out pp (← c.tape N)) := by
  simp only [setup,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  have eq := EvalDistEq.bind_bind_swap (c.tape N)
    (do return (← s.core.setup,← f.setup s.members)) (fun ρ q => out (u,q) ρ)
  simp only [bind_assoc,pure_bind] at eq
  exact eq

theorem cover_at : (p.edit s k x w b v h).covered := by
  have law := setup_after_tape s (fun pp ρ => do return (pp,← s.atTape pp x w ρ))
  simp only [Edit.covered,Model.Attachment.edit,real,present,id_map,bind_assoc,pure_bind]
  exact law

theorem inputs_agree (ok : p.valid x.2 w.messages v) : (p.added s k x w b v h).wired := by
  simp only [Added.wired,Model.Attachment.added,Model.Attachment.edit]
  refine ⟨fun _ => trivial,?_⟩
  intro t ht
  simp only [possible,mem_support_bind_iff,mem_support_pure_iff] at ht
  obtain ⟨u,hu,ρ,_,rfl⟩ := ht
  refine ⟨hu,⟨ok.2.2,fun _ => rfl⟩,EvalDistEq.rfl,?_⟩
  intro y hy
  simp only [possible,atTape,mem_support_bind_iff,mem_support_pure_iff] at hy
  obtain ⟨a,_,r,_,t,ht,rfl⟩ := hy
  obtain ⟨l,_,g,_,rfl⟩ := ht
  exact ⟨rfl,rfl⟩

theorem attached_real_law : (p.edit s k x w b v h).extended =ᵈ p.display s x w v := by
  let out := fun (pp : s.Parameters) (ρ : Fin N → c.Coin) => do
    let π ← s.atTape pp x w ρ
    let y ← p.system.real pp.1 (p.question x.2 (commitments pp.1 x.2 w.messages ρ))
      (p.evidence x.2 w.messages ρ v)
    return ((pp,π),y)
  have law := setup_after_tape s out
  refine EvalDistEq.trans ?_ (law.trans ?_)
  · simp only [Edit.extended,Model.Attachment.edit,out,bind_assoc,pure_bind]
    exact EvalDistEq.rfl
  · refine EvalDistEq.bind_right s.setup fun pp => ?_
    have swap := EvalDistEq.bind_bind_swap (do
      let ρ ← c.tape N
      return (ρ,← s.atTape pp x w ρ)) p.system.setup (fun z hp => do
        let a ← p.system.prove hp pp.1 (p.question x.2 z.2.1) (p.evidence x.2 w.messages z.1 v)
        return ((pp,z.2),hp,a))
    simp only [atTape,bind_assoc,pure_bind] at swap
    simp only [out,atTape,System.real,bind_assoc,pure_bind]
    exact swap

theorem attached_sim_law :
    p.simulate s x b h =ᵈ ((p.edit s k x w b v h).simulated >>=
      (p.edit s k x w b v h).rebuild) := by
  simp only [Model.Attachment.simulate,Edit.rebuild,Model.Attachment.edit,
    Installation.simulated,System.simulated,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right b.setup fun pp => ?_
  exact EvalDistEq.bind_bind_swap h.setup (b.run pp x) fun hp π => do
    return ((pp,π),hp,← h.run hp pp.1 (p.question x.2 π.1))

theorem attachment_preserves_retained_laws : Paper.EditRule.instantiate := by
  intro c I L N f a s k x w b p v h _ ok
  exact ⟨⟨cover_at s k x w b p v h,fun _ _ pass => pass⟩,inputs_agree s k x w b p v h ok,
    attached_real_law s k x w b p v h,attached_sim_law s k x w b p v h⟩

end Existing

end CredProofs.Theory.Composition.Attachment

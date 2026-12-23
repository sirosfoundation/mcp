import Audit.Sanity.Finite
import Audit.Sanity.Private
import VCVio.EvalDist.MeasureTVDist.Bind
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Model.Examples
/- Variations only. Neither fixed proposition has a removable antecedent. -/
-- ALT Prop.bit
example : ∀ ρ : Bool,
    let v : (singleton constant (fun _ => True)).LocalWitness (0 : Fin 1) :=
      ⟨fun _ => (),fun _ => ρ,()⟩
    let informed : (bit.members (0 : Fin 1)).Simulator :=
      ⟨pure (),fun _ _ _ => pure (some ρ)⟩
    distance ((bit.members (0 : Fin 1)).real () bx v)
      ((bit.members (0 : Fin 1)).simulated informed () bx) = 0 := by
  intro ρ
  exact dd _
-- ALT Prop.flag
example : ¬ (∀ k i v, (flag true).eligible k (i,fq) v → v.messages (0 : Fin 1) = true) ∧
    (flag false).eligible false fx previous := by
  have wf : (singleton xorCommit (fun _ => True)).WellFormed fq :=
    ⟨List.nodup_nil,Function.injective_id,by simp [fq,question],
     fun _ => ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j,trivial⟩⟩
  refine ⟨fun hyp => ?_,⟨⟨rfl,wf,trivial⟩,Or.inr rfl,by simp [fx,fq,question],fun _ => trivial⟩⟩
  have wrong : false = true := hyp false false (fw false)
    ⟨⟨rfl,wf,trivial⟩,Or.inl rfl,by simp [fq,question],fun _ => trivial⟩
  contradiction

-- STRONG Ex.labelChoice
example : instance% (fun h : Ex.labelChoice => h 1) := by
  constructor
  · intro ctx b
    let : MeasurableSpace ((Fin 1 → Bool) × Bool) := ⊤
    let tag : Fin 2 → (Fin 1 → Bool) := fun a => Fin.cons (α := fun _ : Fin 1 => Bool) (decide (a.val = 1)) (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Bool)
    let showAt := fun v : Bool => fun a : Fin 2 =>
      (pure (tag a,if ctx = tag a then v else false) : Law ((Fin 1 → Bool) × Bool))
    let price := fun a : Fin 2 => if ctx 0 = decide (a.val = 1) then (1 : Cost) else 0
    change distance (ProbComp.uniformFin 1 >>= showAt b) (ProbComp.uniformFin 1 >>= showAt false) ≤ _
    refine le_trans (measureETVDist_bind_bind_le_lintegral _ _ _ (measurable_of_finite _)
      (measurable_of_finite _) price (Filter.Eventually.of_forall ?_)) ?_
    · intro a
      unfold price
      split
      · exact measureETVDist_le_one _ _
      · rename_i hn
        have ne : ctx ≠ tag a := fun e => hn (congrFun e 0)
        simp [showAt,ne]
    · rw [ProbComp.lintegral_evalDist_uniformFin,Fin.sum_univ_two]
      cases he : ctx 0 <;> norm_num [price,he]
  · apply byEvent _ _ (fun z => z.2 = false)
    · apply (OracleComp.prEvent_eq_one_iff _ _).mpr
      intro z hz
      unfold labelled at hz
      obtain ⟨t,_,h⟩ := (mem_support_bind_iff _ _ _).mp hz
      simp only [id_eq,ite_true] at h
      cases (OracleComp.eq_of_mem_support_pure _ (y := z) h)
      rfl
    · apply (OracleComp.prEvent_eq_zero_iff _ _).mpr
      intro z hz
      unfold labelled at hz
      obtain ⟨t,_,h⟩ := (mem_support_bind_iff _ _ _).mp hz
      simp only [id_eq,ite_true] at h
      cases (OracleComp.eq_of_mem_support_pure _ (y := z) h)
      exact (show true ≠ false by decide)
-- STRONG Lem.sandwich
example : instance% (fun h : Lem.sandwich => (h s () x w ok (sim false)).2 (hs false) 0) := by
  refine ⟨priv,law _,?_⟩
  exact (calibrated () x w ok).trans zero_le
end Sanity

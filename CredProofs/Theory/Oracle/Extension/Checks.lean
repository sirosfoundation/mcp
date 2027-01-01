import CredProofs.Theory.Oracle.Extension.Separation
/-! The finite example obeys the actual layout and shuffle conditions.
Its numerical separation uses exact costs. A coarse bound need not fail. -/
namespace CredProofs.ReplayExtension.Example
open OracleComp ENNReal Primitives Model
open scoped Classical
noncomputable section


theorem layout {m : ℕ} (a : Protocol A Bool Unit Unit Unit Unit Unit m)
    (issued : a.issued () ()) (addr : Function.Injective (a.key ()))
    (comp : ∀ i u v, a.compatible i u v ↔ u ≠ v) :
    (fixed a d).layout ⟨0,1,1,1⟩ := by
  refine ⟨uniform,by simp,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    change probability (pure () : Law Unit) (· = n) = ((Fintype.card Unit : ℕ) : Cost)⁻¹
    simp [probability]
  · intro z hz
    change possible (pure init) z at hz
    rw [possible,mem_support_pure_iff] at hz
    subst z
    exact ⟨⟨[],le_rfl,fun _ h => by contradiction⟩,fun _ _ => issued⟩
  · exact fun _ => ⟨[()],le_rfl,fun _ _ => by simp⟩
  · intro k
    by_cases h : ∃ i, a.key () i = k
    · obtain ⟨j,rfl⟩ := h
      refine ⟨[j],le_rfl,?_⟩
      rintro i ⟨p,h⟩
      exact List.mem_singleton.mpr (addr h)
    · refine ⟨[],by simp,?_⟩
      rintro i ⟨p,h'⟩
      exact False.elim (h ⟨i,h'⟩)
  · intro i w
    refine ⟨[w],le_rfl,?_⟩
    intro v h
    exact List.mem_singleton.mpr (not_not.mp (mt (comp i w v).mpr h)).symm
  · exact fun i w h => (comp _ _ _).mp h rfl
  · exact fun _ _ _ h => congrArg Sum.inl h

theorem finite :
    X.layout ⟨0,1,1,1⟩ ∧ Y.layout ⟨0,1,1,1⟩ ∧ Replay.randomOrder sh :=
  ⟨layout f trivial Function.injective_id (fun _ _ _ => Iff.rfl),
   layout g trivial (Fin.castSucc_injective 1) (fun _ _ _ => Iff.rfl),order⟩

end
end CredProofs.ReplayExtension.Example

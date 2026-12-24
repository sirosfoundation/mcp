import CredProofs.Foundations.Law

/-! Appendix on credential relations. When the enrollment row contains raw
attributes, compare only vectors admitted for the same holder in the same
experiment. The encoding may depend on the sampled setup. -/
namespace CredProofs.Theory.Composition.Disclosure
open OracleComp

variable {Z M F : Type} {L : Nat} (trial : Law Z) (accepted : Z → Prop)
    (encode : Z → M → F) (allowed : Z → (Fin L → M) → Prop)
    (row : Z → (Fin L → M) → Prop) (values : Z → Fin L → F)

def matched (z : Z) :=
  ∃ x, row z x ∧ allowed z x ∧ encode z ∘ x = values z

def identified (z : Z) :=
  ∃ x, row z x ∧ allowed z x ∧ encode z ∘ x = values z ∧
    ∀ y, allowed z y → encode z ∘ y = values z → y = x

def collision (z : Z) :=
  ∃ x y, row z x ∧ allowed z x ∧ allowed z y ∧
    encode z ∘ x = values z ∧ encode z ∘ y = encode z ∘ x ∧ y ≠ x

theorem raw_or_collision (z : Z) (h : matched encode allowed row values z) :
    identified encode allowed row values z ∨ collision encode allowed row values z := by
  obtain ⟨x,hr,ha,he⟩ := h
  apply or_iff_not_imp_right.mpr
  intro no
  refine ⟨x,hr,ha,he,fun y hy ey => ?_⟩
  by_contra ne
  exact no ⟨x,y,hr,ha,hy,he,ey.trans he.symm,ne⟩

theorem raw_allowance :
    probability trial (fun z => accepted z ∧ ¬ identified encode allowed row values z) ≤
      probability trial (fun z => accepted z ∧ ¬ matched encode allowed row values z) +
      probability trial (fun z => accepted z ∧ collision encode allowed row values z) := by
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono
  intro z h
  apply or_iff_not_imp_right.mpr
  intro no
  exact ⟨h.1,fun ok => no ⟨h.1,(raw_or_collision encode allowed row values z ok).resolve_left h.2⟩⟩

theorem raw_injective
    (inj : ∀ z x y, allowed z x → allowed z y → encode z ∘ x = encode z ∘ y → x = y) :
    probability trial (fun z => accepted z ∧ ¬ identified encode allowed row values z) ≤
      probability trial (fun z => accepted z ∧ ¬ matched encode allowed row values z) := by
  apply prEvent_mono
  intro z h
  refine ⟨h.1,fun ok => ?_⟩
  obtain ⟨x,y,_,hx,hy,_,eq,ne⟩ :=
    (raw_or_collision encode allowed row values z ok).resolve_left h.2
  exact ne (inj z y x hy hx eq)

end CredProofs.Theory.Composition.Disclosure

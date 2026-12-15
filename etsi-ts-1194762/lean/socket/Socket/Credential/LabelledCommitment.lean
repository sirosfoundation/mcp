-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.CompositeKnowledge
import Socket.Credential.SetupDependentCommitment

/-! # A public label tests the order of quantifiers for hiding

Append an independent public label and one match bit to an
arbitrary commitment scheme. A binding report still requires a
binding report against the base scheme. For fixed values the extra
loss is small if the label is diffuse. If the simulated value is
chosen after setup the match bit can distinguish with certainty. -/

namespace Socket.Credential.Disclosure.Abstract.Commitment.Label

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Session Session.Visible Selected.Side.Composite

variable {F R U G I : Type} [DecidableEq I]
    (c : Commitment F R U G) (seed : ProbComp I) (label : F → Option I)

def showLabel (m : F) (i : I) := decide (label m = some i)

def marked : Commitment F R (U × I) (G × Bool) where
  setup := showWith c.setup (fun _ => seed)
  coins z := c.coins z.1
  apply z a r := (c.apply z.1 a r,showLabel label a z.2)
  dummy z := (fun g => (g,false)) <$> c.dummy z.1

def forward (b : BindingProgram (U × I) F R) : BindingProgram U F R :=
  fun u => seed >>= fun i => b (u,i)

theorem drop (z : U × I) (w : Option (OpeningPair F R)) :
    Win (marked c seed label) z w → Win c z.1 w := by
  rintro ⟨p,h,ne,e⟩
  exact ⟨p,h,ne,congrArg Prod.fst e⟩

theorem binding (accept : BindingProgram (U × I) F R → Prop)
    (base : BindingProgram U F R → Prop)
    (allowed : ∀ b, accept b → base (forward seed b))
    (β : ℝ≥0∞) (binds : Secure c base β) :
    Secure (marked c seed label) accept β := by
  intro b ok
  have E := binds _ (allowed b ok)
  refine (prEvent_mono _ _ (fun z => Win c z.1.1 z.2)
    (fun z => drop c seed label z.1 z.2)).trans ?_
  simp only [marked,showWith,forward,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def] at E ⊢
  exact E

def pack (m : F) (z : U × G) (i : I) : (U × I) × G × Bool :=
  ((z.1,i),z.2,showLabel label m i)

def tag (m : F) (z : U × G) := pack label m z <$> seed

theorem extendBase (a : F) :
    (marked c seed label).single a =ᵈ (c.single a >>= tag seed label a) := by
  simp only [marked,single,exposed,showWith,tag,pack,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  exact EvalDistEq.bind_bind_swap _ _ _

noncomputable def hit (a : F) := Pr{let i ← seed}[label a = some i]

theorem markCost (a b : F) (z : U × G) : distance (tag seed label a z) (tag seed label b z) ≤
    hit seed label a + hit seed label b := by
  let : MeasurableSpace ((U × I) × G × Bool) := ⊤
  refine iSup_le fun B => ?_
  have step (x y : F) (order : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : 𝒟[tag seed label x z] B.1 ≤
      𝒟[tag seed label y z] B.1 + (hit seed label a + hit seed label b) := by
    have H := prEvent_or_le seed (fun i => pack label y z i ∈ B.1)
      (fun i => label a = some i ∨ label b = some i)
    have measure (d : F) : Pr{let i ← seed}[pack label d z i ∈ B.1] =
        𝒟[tag seed label d z] B.1 := by
      have E := prEvent_eq_evalDist_of_discrete (tag seed label d z) (· ∈ B.1)
      rw [tag,prEvent_map,Set.ofPred_mem_eq] at E
      exact E
    rw [← measure x,← measure y]
    refine le_trans ?_ (H.trans (add_le_add le_rfl (prEvent_or_le _ _ _)))
    apply prEvent_mono
    intro i hi
    by_cases h : label a = some i ∨ label b = some i
    · exact Or.inr h
    · push Not at h
      left
      rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [pack,showLabel,h.1,h.2] using hi
  exact ENNReal.absDiff_le_iff.mpr ⟨step a b (.inl ⟨rfl,rfl⟩),step b a (.inr ⟨rfl,rfl⟩)⟩


theorem fixed (a b : F) :
    distance ((marked c seed label).single a) ((marked c seed label).single b) ≤
      distance (c.single a) (c.single b) + (hit seed label a + hit seed label b) := by
  let : MeasurableSpace ((U × I) × G × Bool) := ⊤
  refine (measureETVDist_congr (extendBase c seed label a) (extendBase c seed label b)).trans_le ?_
  exact distance_bind _ _ _ _ le_rfl (markCost seed label a b)

theorem sparse [Fintype I] [SampleableType I] (a : F) :
    hit ($ᵗ I) label a ≤ (Fintype.card I : ℝ≥0∞)⁻¹ := by
  unfold hit
  cases h : label a with
  | none => simp
  | some i =>
    have E : Pr{let j ← ($ᵗ I : ProbComp _)}[label a = some j] =
        Pr{let j ← ($ᵗ I : ProbComp _)}[j = i] := by
      apply prEvent_congr
      intro j
      simp [h,eq_comm]
    simp only [h] at E
    rw [E,SampleableType.prEvent_uniformSample]
    simp [Finset.filter_eq']

theorem fixedUniform [Fintype I] [SampleableType I] (a b : F) :
    distance ((marked c ($ᵗ I) label).single a) ((marked c ($ᵗ I) label).single b) ≤
      distance (c.single a) (c.single b) + 2 * (Fintype.card I : ℝ≥0∞)⁻¹ := by
  rw [two_mul]
  exact (fixed c _ label a b).trans (add_le_add le_rfl
    (add_le_add (sparse label a) (sparse label b)))

def flag (z : (U × I) × G × Bool) := z.2.2

theorem flagLaw (value : U × I → F) (bit : Bool)
    (e : ∀ z, showLabel label (value z) z.2 = bit) :
    flag <$> (marked c seed label).chosen value =ᵈ (pure bit : ProbComp Bool) := by
  unfold chosen exposed
  rw [map_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (marked c seed label).setup _)
  refine EvalDistEq.bind_right _ fun z => ?_
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,flag,marked,e]
  exact EvalDistEq.bind_const _ _

/-- At every width the public setup supplies a value that the
added bit identifies perfectly. The original value has no label. -/
theorem selected (a : F) (v : I → F) (ha : label a = none)
    (hv : ∀ i, label (v i) = some i) :
    distance ((marked c seed label).single a)
      ((marked c seed label).chosen (fun z => v z.2)) = 1 := by
  let : MeasurableSpace ((U × I) × G × Bool) := ⊤
  let : MeasurableSpace Bool := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  have X := flagLaw c seed label (fun _ => a) false (by simp [showLabel,ha])
  have Y := flagLaw c seed label (fun z => v z.2) true (by simp [showLabel,hv])
  have E := measureETVDist_congr X Y
  rw [measureETVDist_pure_pure_of_ne (by decide : false ≠ true)] at E
  exact E.ge.trans (distance_map _ _ _)

end Socket.Credential.Disclosure.Abstract.Commitment.Label

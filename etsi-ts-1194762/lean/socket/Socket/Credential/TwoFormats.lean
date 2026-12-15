-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SubstitutionKnowledge
import Mathlib.Algebra.Field.ZMod

/-! # Regression for a changed core and two overlapping predicates

Both toy encodings deliberately transmit witnesses in the clear.
This tests typing, transfer of the local knowledge theorem, honest
verification and the projected law. Neither toy authenticates against
forgery, hides the messages or has secure commitment parameters. -/

namespace Socket.Credential.Disclosure.TwoFormats

open Independent OracleComp OracleSpec Request

private abbrev Z := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev Vec := Fin 5 → Z
private abbrev Block (n : ℕ) := Fin n → Z × Z
private abbrev Point := Fin 3 → Z
private abbrev Y (_ : Fin 2) := Block 2 × Z

private def sum (m : Vec) : Z := m 0 + m 1 + m 2 + m 3 + m 4
private def first (k : Z) (m : Vec) (z : Z) := z = k + sum m
private def second (k : Z × Z) (m : Vec) (z : Bool × Z) :=
  z.1 = true ∧ z.2 = k.1 + k.2 * sum m

private def cols (i : Fin 3) : Fin 5 := if i = 0 then 1 else if i = 1 then 3 else 4
private def subsetCols (p : Fin 2) (j : Fin 2) : Fin 3 :=
  if p = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 1 else 2)

private def X : Request Z Z Z Z 5 3 2 where
  context := 8
  verify := first
  revealed := [(0,3)]
  committed := cols
  width _ := 2
  select := subsetCols
  Aux _ := Z
  predicate p m a := m.length = 2 ∧ a = m.getD 0 0 + (p.val + 2 : Z) * m.getD 1 0
  unique := by unfold Function.Injective; decide
  distinct := by decide
  disjoint := by rw [List.disjoint_left]; decide
  subset := by unfold Function.Injective; decide

private def X' := X.replace second
private def row (j : Fin 5) : Z := j.val + 3
private def w : X.Witness :=
  ⟨row,5,fun p => (if p = 0 then 4 else 5 : Z)⟩
private def k : Z × Z := (4,2)
private def a : Bool × Z := (true,10)
private def w' : X'.Witness := X.reissue second w a
private def gate (_ : PedGens Z) (_ : Point) := true

private theorem valid : X.Valid 2 w := by
  refine ⟨by change first 2 row 5; unfold first; decide,?_,?_⟩
  · intro j hj
    change j ∈ ([(0,3)] : List (Fin 5 × Z)) at hj
    cases List.mem_singleton.mp hj
    exact (by decide : row 0 = 3)
  · unfold X
    decide

private theorem valid' : X'.Valid k w' :=
  X.reissue_valid w valid second (by unfold second; decide : second k w.messages a)

private abbrev ProofA := Block 3 × Vec × Z
private abbrev ProofB := (Vec × (Bool × Z)) × Block 3

private def C : X.Core Z ProofA where
  produce _ _ _ op u := pure (op,u)
  check g pk x y := X.Local g pk 0 x.1.2 y.1 y.2
  simulate _ _ _ := pure (fun _ => (0,0),row,0)

private def C' : X'.Core Z ProofB where
  produce _ _ _ op u := pure (u,op)
  check g pk x y := X'.Local g pk 0 x.1.2 y.2 y.1
  simulate _ _ _ := pure ((row,(false,0)),fun _ => (0,0))

private def M : X.Plugins Z Y := fun p => {
  produce := fun _ _ op u => pure (op,u)
  check := fun g x y =>
    (∀ i, Opens g (x.2 i) (y.1 i)) ∧ X.predicate p (List.ofFn fun i => (y.1 i).1) y.2
  simulate := fun _ _ => pure (fun _ => (0,0),0) }

private def old := X.install gate C M
private def new := X'.install gate C' M

/-- Both real presentations check. The projection includes the entire
commitment vector and both proof objects in order, even at the repeated
coordinate. The respective proof objects at position zero have different types. -/
theorem reissued (g : PedGens Z) :
    (Pr{let t ← old.present g 2 w}[old.accepts g 2 t] = 1) ∧
    (Pr{let t ← new.present g k w'}[new.accepts g k t] = 1) ∧
    (moduleView <$> old.present g 2 w =ᵈ moduleView <$> new.present g k w') := by
  refine ⟨old.perfect g 2 (fun _ => rfl) ?_ w valid,
    new.perfect g k (fun _ => rfl) ?_ w' valid',
    X.moduleView_reissue gate C M second C' g 2 k w a⟩
  · intro i c op u h
    apply (prEvent_eq_one_iff _ _).mpr
    cases i using Fin.cases with
    | zero =>
      intro y hy
      change y ∈ support (pure (op,u) : ProbComp ProofA) at hy
      rw [support_pure] at hy
      have eq := Set.mem_singleton_iff.mp hy
      subst y
      exact h
    | succ p =>
      intro y hy
      change y ∈ support (pure (op,u) : ProbComp (Y p)) at hy
      rw [support_pure] at hy
      have eq := Set.mem_singleton_iff.mp hy
      subst y
      exact h
  · intro i c op u h
    apply (prEvent_eq_one_iff _ _).mpr
    cases i using Fin.cases with
    | zero =>
      intro y hy
      change y ∈ support (pure (u,op) : ProbComp ProofB) at hy
      rw [support_pure] at hy
      have eq := Set.mem_singleton_iff.mp hy
      subst y
      exact h
    | succ p =>
      intro y hy
      change y ∈ support (pure (op,u) : ProbComp (Y p)) at hy
      rw [support_pure] at hy
      have eq := Set.mem_singleton_iff.mp hy
      subst y
      exact h

private def everyone : ClassOfProvers Z 3 Y := fun _ _ _ => True

/-- Each clear proof supplies the opening and witness on every accepted
projection. This property does not mention a credential encoding. -/
theorem modules (setup : ProbComp (PedGens Z)) :
    X.ModuleKnowledge M setup everyone (fun _ => 0) := by
  intro p S A _
  refine ⟨fun g t => pure (A.prove g t).2,?_⟩
  apply le_of_eq
  apply (prEvent_eq_zero_iff _ _).mpr
  intro z hz
  rw [moduleTrial,mem_support_bind_iff] at hz
  obtain ⟨g,_,hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨t,_,hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  change y ∈ support (pure (A.prove g t).2 : ProbComp (Option (Y p))) at hy
  rw [support_pure] at hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  rintro ⟨⟨⟨op,u⟩,eq,h⟩,no⟩
  exact no ⟨op,u,eq,h⟩

/-- The first credential's module guarantee applies to every projected
prover under the second format. -/
theorem transferred (setup : ProbComp (PedGens Z)) :
    X'.ModuleKnowledge M setup everyone (fun _ => 0) :=
  (X.moduleKnowledge_replace M setup second everyone _).mpr (modules setup)

variable {T : Type}

private def extractB : X'.CoreReader Z T ProofB Y := fun _ _ _ out =>
  pure (out.2.map fun y => ((y 0).2, (y 0).1))

private theorem coreSuccess (setup : ProbComp (PedGens Z))
    (A : Protocol.Prover Z (Z × Z) T 3 (Packages ProofB Y))
    (r : ∀ p, X.ModuleReader Z ((Z × Z) × T) p) :
    new.localError A (X'.readers extractB r) setup 0 = 0 := by
  apply (prEvent_eq_zero_iff _ _).mpr
  intro z hz
  rw [Protocol.trial,mem_support_bind_iff] at hz
  obtain ⟨s,_,hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  rintro ⟨⟨y,hy,h⟩,no⟩
  change v ∈ support (pure (s.2.2.2.2.2.map fun b => ((b 0).2,(b 0).1)) :
    ProbComp (X'.LocalReturn 0)) at hv
  rw [support_pure] at hv
  have eq := Set.mem_singleton_iff.mp hv
  refine no ⟨(y 0).2,(y 0).1,?_,h⟩
  exact eq.trans (congrArg (Option.map fun b => ((b 0).2,(b 0).1)) hy)

/-- Every remaining failure after substitution is charged to the
binding experiment. That term need not be small in the toy instance. -/
theorem joint (setup : ProbComp (PedGens Z))
    (nz : ∀ g ∈ support setup, g.Y1 ≠ 0)
    (A : Protocol.Prover Z (Z × Z) T 3 (Packages ProofB Y)) :
    ∃ r : ∀ p, X.ModuleReader Z ((Z × Z) × T) p,
    let d := new.projected A (X'.readers extractB r)
    (Prod.fst <$> d.joint setup =ᵈ d.original setup) ∧
      Pr{let z ← d.joint setup}[
        new.accepts z.1.1 z.1.2.1 z.1.2.2.2.2 ∧
        ¬ X'.Returned z.1.1 z.1.2.1 z.1.2.2.2 z.2.1 z.2.2] ≤ d.bindingAdvantage setup := by
  obtain ⟨r,law,h⟩ := X.replacementKnowledge M setup gate second C' A extractB nz
    everyone _ (modules setup) (fun _ => trivial)
  refine ⟨r,law,?_⟩
  have zero := coreSuccess setup A r
  unfold new X' at zero
  simp only [zero,Finset.sum_const_zero,add_zero,zero_add] at h
  exact h

end Socket.Credential.Disclosure.TwoFormats

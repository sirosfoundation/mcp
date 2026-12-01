-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Slot.Derived

/-!
# P1.31 The derived-challenge bridge: the coupled worlds

The two forms of slot 2 (`Socket/Slot/Derived.lean`) run on one joint state `BState`:
- `c₁`, `c₂`: the root and derivation caches of the annex's form (`twoImpl`);
- `T`, `s₁`, `s₂`: the tuple cache and the translation's records of the one-answer form;
- `seen`: the roots returned so far or used in derivation queries; `bad`: a fresh root was seen.

`hA` is the annex's form with **eager derivations**: a fresh root `r` comes with a uniform tuple
`d` that fills the undefined derivations `(r, i)` (`fill`); it keeps the one-answer form's
records as ghosts. `hB` is the one-answer form (the translation over the tuple oracle), keeping
the annex's caches as ghosts. Off `bad` and under `BInv` both answer every query with the same
computation (`Socket/Proofs/Derived/Agree.lean`). `twoImplE` is the annex's form with eager
derivations alone.
-/

open OracleComp OracleSpec

namespace Socket.Derived

variable {H Root I SubI : Type}

/-- The joint state of the coupled worlds. -/
structure BState (H Root I SubI : Type) where
  c₁ : Cache H Root
  c₂ : Cache (Root × I) SubI
  T : Cache H (Root × (I → SubI))
  s₁ : Cache Root (I → SubI)
  s₂ : Cache (Root × I) SubI
  seen : List Root
  bad : Bool

/-- The initial joint state. -/
def BState.init : BState H Root I SubI :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none, [], false⟩

variable [DecidableEq H] [DecidableEq Root] [DecidableEq I]

/-- Fill the undefined derivations of the root `r` with the tuple `d`. -/
def fill (c₂ : Cache (Root × I) SubI) (r : Root) (d : I → SubI) : Cache (Root × I) SubI :=
  fun k => match c₂ k with
    | some v => some v
    | none => if k.1 = r then some (d k.2) else none

/-- Add a root to the seen list. -/
def addSeen (r : Root) (l : List Root) : List Root :=
  if r ∈ l then l else r :: l

/-- Record the tuple `d` for the root `r` (the translation's `st₁`). -/
def BState.rec₁ (s : BState H Root I SubI) (r : Root) (d : I → SubI) : BState H Root I SubI :=
  ⟨s.c₁, s.c₂, s.T, Function.update s.s₁ r (some d), s.s₂, s.seen, s.bad⟩

/-- A derivation query at `r` was asked. -/
def BState.see (s : BState H Root I SubI) (r : Root) : BState H Root I SubI :=
  ⟨s.c₁, s.c₂, s.T, s.s₁, s.s₂, addSeen r s.seen, s.bad⟩

/-- A fresh derivation answer `v` at `(r, i)`, with the translation's lazy cache `s₂'`. -/
def BState.deriv (s : BState H Root I SubI) (r : Root) (i : I) (v : SubI)
    (s₂' : Cache (Root × I) SubI) : BState H Root I SubI :=
  ⟨s.c₁, Function.update s.c₂ (r, i) (some v), s.T, s.s₁, s₂', addSeen r s.seen, s.bad⟩

/-- The joint state after a fresh root `r` with tuple `d` for `h`. -/
def BState.fresh (s : BState H Root I SubI) (h : H) (r : Root) (d : I → SubI) :
    BState H Root I SubI :=
  ⟨Function.update s.c₁ h (some r), fill s.c₂ r d, Function.update s.T h (some (r, d)),
    Function.update s.s₁ r (some d), s.s₂, r :: s.seen, s.bad || decide (r ∈ s.seen)⟩

variable [SampleableType Root] [SampleableType SubI] [Fintype I]

/-- The annex's form with eager derivations, keeping the one-answer form's records. -/
noncomputable def hA : QueryImpl (TwoSpec H Root I SubI) (StateT (BState H Root I SubI) ProbComp) :=
  fun t => match t with
    | .inl (.inl n) => StateT.lift (liftM (unifSpec.query n))
    | .inl (.inr h) => StateT.mk fun s => match s.c₁ h with
      | some r => pure (r, match s.T h with
          | some rd => s.rec₁ rd.1 rd.2
          | none => s)
      | none => do
          let r ← $ᵗ Root
          let d ← $ᵗ (I → SubI)
          pure (r, s.fresh h r d)
    | .inr (r, i) => StateT.mk fun s => match s.c₂ (r, i) with
      | some v => pure (v, s.see r)
      | none => do
          let v ← $ᵗ SubI
          pure (v, s.deriv r i v
            (if s.s₁ r = none then Function.update s.s₂ (r, i) (some v) else s.s₂))

/-- The one-answer form, keeping the annex's caches. -/
noncomputable def hB : QueryImpl (TwoSpec H Root I SubI) (StateT (BState H Root I SubI) ProbComp) :=
  fun t => match t with
    | .inl (.inl n) => StateT.lift (liftM (unifSpec.query n))
    | .inl (.inr h) => StateT.mk fun s => match s.T h with
      | some rd => pure (rd.1, s.rec₁ rd.1 rd.2)
      | none => do
          let rd ← $ᵗ (Root × (I → SubI))
          pure (rd.1, s.fresh h rd.1 rd.2)
    | .inr (r, i) => StateT.mk fun s => match s.s₁ r with
      | some d => pure (d i, s.see r)
      | none => match s.s₂ (r, i) with
        | some v => pure (v, s.see r)
        | none => do
            let v ← $ᵗ SubI
            pure (v, s.deriv r i v (Function.update s.s₂ (r, i) (some v)))

/-- The annex's form with eager derivations alone. -/
noncomputable def twoImplE : QueryImpl (TwoSpec H Root I SubI)
    (StateT (Cache H Root × Cache (Root × I) SubI) ProbComp) :=
  fun t => match t with
    | .inl (.inl n) => StateT.lift (liftM (unifSpec.query n))
    | .inl (.inr h) => StateT.mk fun st => match st.1 h with
      | some r => pure (r, st)
      | none => do
          let r ← $ᵗ Root
          let d ← $ᵗ (I → SubI)
          pure (r, (Function.update st.1 h (some r), fill st.2 r d))
    | .inr q => StateT.mk fun st => do
        let (v, c₂) ← (roStep q).run st.2
        pure (v, (st.1, c₂))

/-- The invariant of the coupled worlds off `bad`. -/
structure BInv (s : BState H Root I SubI) : Prop where
  c₁_T : ∀ h, s.c₁ h = (s.T h).map Prod.fst
  T_s₁ : ∀ h r d, s.T h = some (r, d) → s.s₁ r = some d
  T_c₂ : ∀ h r d i, s.T h = some (r, d) → s.c₂ (r, i) = some (d i)
  s₁_T : ∀ r d, s.s₁ r = some d → ∃ h, s.T h = some (r, d)
  s₂_c₂ : ∀ r i, s.s₁ r = none → s.c₂ (r, i) = s.s₂ (r, i)
  c₂_seen : ∀ r i, (s.c₂ (r, i)).isSome → r ∈ s.seen
  T_seen : ∀ h r d, s.T h = some (r, d) → r ∈ s.seen
  T_inj : ∀ h h' r d d', s.T h = some (r, d) → s.T h' = some (r, d') → h = h'

end Socket.Derived

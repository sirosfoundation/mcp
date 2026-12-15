-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Interface
import Mathlib.Data.List.Nodup

/-! # A common opening for each signed coordinate

A core enumerates commitments by position. A module selects positions,
which need not be consecutive, and distinct modules may overlap. If the
core commits at most once to each signed coordinate, an aligned return
induces a single indexed assignment as in committed disclosure. The
blinding is unconstrained on coordinates outside the committed set.
This is a deterministic statement about the returned data. -/

namespace Socket.Credential.Frame

variable {F G Msg Out : Type} {L P : ℕ} {I : Scheme F L} (X : Frame I G Msg Out P)

/-- The signed coordinates of one module in its own order. -/
def selectedCoordinates (o : Out) (p : Fin P) : List (Fin L) :=
  (X.wire p o).filterMap fun b => (X.indices o)[b]?

private theorem index_openings [Zero F] (js : List (Fin L)) (ops : List (F × F))
    (m : Fin L → F) (uniq : js.Nodup) (values : ops.map Prod.fst = js.map m) :
    ∃ ρ : Fin L → F, ops = js.map (fun j => (m j, ρ j)) := by
  refine ⟨fun j => (ops.getD (js.idxOf j) (0,0)).2, ?_⟩
  have len : ops.length = js.length := by simpa using congrArg List.length values
  apply List.ext_getElem (by simp [len])
  intro i hi _
  have hj : i < js.length := len ▸ hi
  have h := congrArg (fun xs => xs[i]?) values
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at h
  simp only [List.getElem_map, uniq.idxOf_getElem i hj, List.getD,
    List.getElem?_eq_getElem hi, Option.getD_some, ← h]

private theorem map_selected {J B : Type} (js : List J) (ws : List ℕ)
    (f : J → B) (d : B) (bounds : ∀ b ∈ ws, b < js.length) :
    (ws.filterMap (fun b => js[b]?)).map f = ws.map (fun b => (js.map f).getD b d) := by
  rw [List.map_filterMap, ← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro b mem
  simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem (bounds b mem)]

variable [Field F] [AddCommGroup G] [Module F G]

/-- Every module gets its exact ordered slice of one witness. No wire
is dropped. The issuer predicate still guards the local relation. -/
def CoordinateModule (o : Out) (v : Vector F L I.Auth) (r : X.Results)
    (ρ : Fin L → F) (p : Fin P) : Prop :=
  let ids := X.selectedCoordinates o p
  let ops := ids.map fun j => (v.values j, ρ j)
  let s := X.statement p o
  ids.length = (X.wire p o).length ∧
  (∀ j ∈ ids, j ∈ X.indices o) ∧
  ∃ w, r p = .inl (ops,w) ∧
    List.Forall₂ (Opens X.pg) ((X.meaning p).commits s) ops ∧
    ((X.meaning p).iss s (ids.map v.values) → (X.meaning p).rel s ops w)

/-- One blinding assignment serves the whole retained presentation.
The issuer and context, actual authentication witness, disclosures, and
the opening pairs returned by all plugins are preserved. -/
theorem sharedCoordinates (k : I.Key) (o : Out) (v : Vector F L I.Auth) (r : X.Results)
    (issuer : X.BoundTo k o) (wired : X.Wired o) (uniq : (X.indices o).Nodup)
    (core : X.CoreHolds k o (.inl v)) (agree : X.Aligned o v r) :
    I.verifies k (I.domain (I.pk k)) v.values v.witness ∧
    (∀ a ∈ X.disclosed o, v.values a.1 = X.enc a.2) ∧
    ∃ ρ : Fin L → F,
      v.ops = (X.indices o).map (fun j => (v.values j, ρ j)) ∧
      List.Forall₂ (Opens X.pg) (X.commitments o)
        ((X.indices o).map fun j => (v.values j, ρ j)) ∧
      ∀ p, X.CoordinateModule o v r ρ p := by
  obtain ⟨openings, values, disclosures, auth⟩ := core
  obtain ⟨ρ, eq⟩ := index_openings (X.indices o) v.ops v.values uniq values
  rw [issuer.2, issuer.1] at auth
  refine ⟨auth, disclosures, ρ, eq, eq ▸ openings, ?_⟩
  intro p
  have len : (X.commitments o).length = (X.indices o).length := by
    simpa [eq] using openings.length_eq
  have bounds : ∀ b ∈ X.wire p o, b < (X.indices o).length :=
    fun b hb => len ▸ (wired p).1 b hb
  obtain ⟨ops, w, real, exactOps, _, opens, rel⟩ := agree p
  have h : (X.selectedCoordinates o p).map (fun j => (v.values j, ρ j)) = ops := by
    rw [selectedCoordinates, map_selected _ _ _ (0,0) bounds, ← eq, ← exactOps]
  refine ⟨?_, ?_, w, ?_⟩
  · simpa [exactOps] using congrArg List.length h
  · intro j hj
    obtain ⟨b, _, hbj⟩ := List.mem_filterMap.mp hj
    exact List.mem_iff_getElem?.mpr ⟨b, hbj⟩
  · have messages : ops.map Prod.fst = (X.selectedCoordinates o p).map v.values := by
      rw [← h, List.map_map]
      rfl
    rw [h, ← messages]
    exact ⟨real, opens, rel⟩

end Socket.Credential.Frame

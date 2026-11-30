-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.BadTotal
import Socket.Proofs.Derived.Defer
import Mathlib.Data.List.GetD

/-!
# P1.41 The derived-challenge bridge: the verifier as part of the prover

`withVer hs P` runs the prover, then the verifier's queries for every slot-2 hash input of its
output (`verBody`). The two experiments are its runs:
* `twoExp_eq`: the annex's form is `withVer hs P` against `twoImpl`;
* `tupleExp_eq`: the one-answer form is `withVer hs P` against `compImpl` (the verifier's root
  query records the tuple, and its derivation queries read it back, `getD_idxOf`);
* **`badTotal`**: `withVer hs P` against `hA` sets `bad` with probability at most
  `(qH + n)·(qH + n + qG)/|Root|`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

variable {H Root I SubI Out : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I] [Inhabited SubI]

/-- The prover followed by the verifier's queries. -/
noncomputable def withVer (hs : Out → List H) (P : OracleComp (TwoSpec H Root I SubI) Out) :
    OracleComp (TwoSpec H Root I SubI) (Out × List (Root × (I → SubI))) := do
  let o ← P
  let vs ← (hs o).mapM (verBody (I := I) (SubI := SubI))
  pure (o, vs)

omit [DecidableEq H] [DecidableEq Root] [SampleableType Root] [SampleableType SubI] in
theorem getD_idxOf (d : I → SubI) (i : I) :
    ((Finset.univ.toList).map d).getD ((Finset.univ.toList).idxOf i) default = d i := by
  have hi : (Finset.univ.toList).idxOf i < (Finset.univ.toList).length :=
    List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i))
  rw [List.getD_eq_getElem ((Finset.univ.toList).map d) default (by simpa using hi),
    List.getElem_map, List.getElem_idxOf]

theorem derivs_comp (r : Root) (d : I → SubI) : ∀ (js : List I)
    (st : Cache Root (I → SubI) × Cache (Root × I) SubI) (T : Cache H (Root × (I → SubI))),
    st.1 r = some d →
    (simulateQ compImpl (derivs (H := H) r js)).run (st, T) = pure (js.map d, (st, T)) := by
  intro js
  induction js with
  | nil => intro st T _; simp [derivs]
  | cons i js ih =>
    intro st T hd
    have h1 : (compImpl (H := H) (.inr (r, i))).run (st, T) = pure (d i, (st, T)) := by
      simp only [compImpl, StateT.run_mk]
      rw [translateImpl_run_deriv]
      simp [hd]
    have := ih st T hd
    simp only [derivs] at this ⊢
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, h1, pure_bind, this, List.map_cons]

theorem compImpl_root_run (h : H) (st : Cache Root (I → SubI) × Cache (Root × I) SubI)
    (T : Cache H (Root × (I → SubI))) :
    (compImpl (.inl (.inr h))).run (st, T) = (roStep h).run T >>= fun z =>
      pure (z.1.1, ((Function.update st.1 z.1.1 (some z.1.2), st.2), z.2)) := by
  simp only [compImpl, StateT.run_mk]
  rw [translateImpl_run_root]
  simp [simulateQ_bind, simulateQ_spec_query, roImpl, map_bind]

theorem verBody_comp (h : H) (st : Cache Root (I → SubI) × Cache (Root × I) SubI)
    (T : Cache H (Root × (I → SubI))) :
    (simulateQ compImpl (verBody (I := I) (SubI := SubI) h)).run (st, T) =
      (roStep h).run T >>= fun z =>
        pure (z.1, ((Function.update st.1 z.1.1 (some z.1.2), st.2), z.2)) := by
  simp only [verBody, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure]
  rw [compImpl_root_run, bind_assoc]
  refine bind_congr fun z => ?_
  rw [pure_bind, derivs_comp z.1.1 z.1.2 _ _ _ (by simp), pure_bind]
  congr 2
  exact Prod.ext rfl (funext fun i => getD_idxOf z.1.2 i)

theorem ver_comp : ∀ (l : List H) (st : Cache Root (I → SubI) × Cache (Root × I) SubI)
    (T : Cache H (Root × (I → SubI))),
    (fun w => (w.1, w.2.2)) <$>
      (simulateQ compImpl (l.mapM (verBody (I := I) (SubI := SubI)))).run (st, T) =
      (l.mapM fun h => roStep (D := H) (R := Root × (I → SubI)) h).run T := by
  intro l
  induction l with
  | nil => intro st T; simp
  | cons h l ih =>
    intro st T
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      verBody_comp, bind_assoc, pure_bind, map_bind]
    refine bind_congr fun z => ?_
    rw [← ih (Function.update st.1 z.1.1 (some z.1.2), st.2) z.2, bind_map_left]
    simp

theorem twoExp_eq (hs : Out → List H) (P : OracleComp (TwoSpec H Root I SubI) Out) :
    twoExp hs P = Prod.fst <$> (simulateQ twoImpl (withVer hs P)).run
      ((fun _ => none), (fun _ => none)) := by
  unfold twoExp withVer
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind,
    map_pure, simulateQ_list_mapM, verBody, derivs]

theorem tupleExp_eq (hs : Out → List H) (P : OracleComp (TwoSpec H Root I SubI) Out) :
    tupleExp hs P = Prod.fst <$> (simulateQ compImpl (withVer hs P)).run
      (((fun _ => none), (fun _ => none)), (fun _ => none)) := by
  have hc := simulateQ_StateT_StateT_compose translateImpl roImpl compImpl
    (fun q s c => compImpl_bridge q s c) P ((fun _ => none), (fun _ => none)) (fun _ => none)
  unfold tupleExp translate withVer
  rw [simulateQ_map, StateT.run_map, hc]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind,
    map_pure, Functor.map_map, bind_map_left]
  refine bind_congr fun z => ?_
  obtain ⟨o, st, T⟩ := z
  rw [← ver_comp (hs o) st T, bind_map_left]

end Socket.Derived

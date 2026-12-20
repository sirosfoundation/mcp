-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.VisibleSuppression
import Socket.Proofs.Priv.Stat

/-! # Exact visible distance when a public projection can already have failed -/

namespace Socket.Credential.Session
open OracleComp OracleSpec ENNReal MeasureTheory

variable {X Y : Type}
    (coin : ProbComp X) (marked : X → Prop) [DecidablePred marked]
    (src : ProbComp Y) (seen : Y → Prop) (erase : Y → Y)

def suppress : ProbComp Y := do
  let a ← coin
  let v ← src
  pure (if marked a then erase v else v)

theorem suppression_distance
    (stopped : ∀ v, ¬seen (erase v))
    (fixed : ∀ v, ¬seen v → erase v = v) :
    tv src (suppress coin marked src erase) =
      Pr{let x ← coin}[marked x] * Pr{let v ← src}[seen v] := by
  classical
  let : MeasurableSpace Y := ⊤
  let pair : ProbComp (X × Y) := do
    let a ← coin
    let v ← src
    pure (a,v)
  let project : X × Y → Y := fun z => if marked z.1 then erase z.2 else z.2
  have keep : Prod.snd <$> pair =ᵈ src := by
    simp only [pair,map_bind,map_pure,bind_pure]
    exact EvalDistEq.bind_const _ _
  have change : project <$> pair = suppress coin marked src erase := by
    simp only [pair,map_bind,map_pure,project,suppress]
  have difference (z : X × Y) : z.2 ≠ project z ↔ marked z.1 ∧ seen z.2 := by
    by_cases h : marked z.1
    · simp only [project,h,ite_true,true_and]
      exact ⟨fun ne => Classical.byContradiction fun no => ne (fixed _ no).symm,
        fun yes eq => stopped _ (eq ▸ yes)⟩
    · simp [project,h]
  have bound := oneSided_tv pair Prod.snd project seen (fun z hz => by
    obtain ⟨hm,hv⟩ := (difference z).mp hz
    exact ⟨hv,by simpa only [project,hm,ite_true] using stopped z.2⟩)
  unfold tv at bound ⊢
  rw [← change,measureETVDist_congr keep.symm EvalDistEq.rfl,bound]
  simp only [pair,prEvent_bind_eq_tsum,prEvent_pure,difference]
  rw [prEvent_eq_tsum_ite,prEvent_eq_tsum_ite,← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  by_cases ha : marked a
  · simp [ha]
  · simp [ha]

end Socket.Credential.Session

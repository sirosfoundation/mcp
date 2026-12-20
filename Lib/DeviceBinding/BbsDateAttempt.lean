-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateHonest
import DeviceBinding.G2BbsAbort

/-! # The fresh BBS and DATE attempt

Keep the prepared commitment vector, two BBS randomizers and DATE tape.
Sample the BBS masks first. The resulting addresses use different tags.
The bounds are for a fresh attempt and uniform masks. -/

namespace DeviceBinding.BbsDate.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Prepared
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (w : C.Prepared U)

def remask (m : Masks BLSScalar U N) : C.Prepared U :=
  { w with mask := m, A := w.A, B := w.B, D := w.D }

abbrev answers (a b : FieldWord) : Fin 2 → FieldWord := Fin.cases a (fun _ => b)

open Classical in
noncomputable def emit (a b : FieldWord) : Option (Decorated (Packet L N Msg)) :=
  if w.Valid (answers a b) then some (w.reply (answers a b),answers a b) else none

theorem emit_none (a b : FieldWord) : w.emit a b = none ↔ ¬ w.Valid (answers a b) := by
  simp [emit]

noncomputable def attempt : StateT (Cache Addresses FieldWord) ProbComp
    (Option (Decorated (Packet L N Msg))) := do
  let m ← StateT.lift ($ᵗ (Masks BLSScalar U N))
  let v := w.remask m
  let a ← roStep (v.queries 0)
  let b ← roStep (v.queries 1)
  pure (v.emit a b)

theorem disjoint : w.queries 1 ≠ w.queries 0 :=
  fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h)

theorem fresh (σ : Cache Addresses FieldWord)
    (clear : ∀ m i, σ ((w.remask m).queries i) = none) :
    (Prod.fst <$> w.attempt.run σ) =
      (do
        let m ← $ᵗ (Masks BLSScalar U N)
        let a ← $ᵗ FieldWord
        let b ← $ᵗ FieldWord
        pure ((w.remask m).emit a b)) := by
  simp only [attempt,StateT.run_bind,StateT.run_lift,bind_assoc,pure_bind,StateT.run_pure,map_bind]
  apply bind_congr
  intro m
  rw [roStep_run_fresh _ _ (clear m 0),bind_map_left]
  apply bind_congr
  intro a
  have empty : Function.update σ ((w.remask m).queries 0) (some a)
      ((w.remask m).queries 1) = none :=
    (Function.update_of_ne (w.remask m).disjoint _ _).trans (clear m 1)
  rw [roStep_run_fresh _ _ empty,bind_map_left]
  simp only [map_pure]

private theorem point {A B : Type} (P : ProbComp A) (b : B) (p : A → Prop) (q : B → Prop)
    (test : ∀ a, p a ↔ q b) :
    Pr{let a ← P}[p a] = Pr{let x ← (pure b : ProbComp B)}[q x] := by
  by_cases hb : q b
  · rw [prEvent_eq_one_of_forall_mem_support P p (fun a _ => (test a).mpr hb)]
    symm
    apply prEvent_eq_one_of_forall_mem_support
    simpa using hb
  · rw [(prEvent_eq_zero_iff P p).mpr (fun a _ => mt (test a).mp hb)]
    symm
    rw [prEvent_eq_zero_iff]
    simpa using hb

theorem abort_le (σ : Cache Addresses FieldWord)
    (clear : ∀ m i, σ ((w.remask m).queries i) = none)
    (commit : ∀ j, w.stmt.commitments j ≠ 0) :
    Pr{let z ← w.attempt.run σ}[z.1 = none] ≤ bbsChallengeZeroLoss + bbsResponseZeroLoss U N := by
  classical
  have e := w.fresh σ clear
  have obs := congrArg (fun x => Pr{let z ← x}[z = none]) e
  rw [prEvent_map] at obs
  rw [obs]
  let M := Masks BLSScalar U N
  let bad (m : M) (a : FieldWord) := ¬ (w.remask m).Valid (answers a a)
  have sw := EvalDistEq.bind_bind_swap ($ᵗ M) ($ᵗ FieldWord)
    (fun m a => ($ᵗ FieldWord) >>= fun b => pure ((w.remask m).emit a b))
  rw [sw.prEvent_eq]
  let P := ($ᵗ FieldWord) >>= fun a => ($ᵗ M) >>= fun m => pure (m,a)
  have hh : Pr{let z ← (($ᵗ FieldWord) >>= fun a => ($ᵗ M) >>= fun m => ($ᵗ FieldWord) >>= fun b => pure ((w.remask m).emit a b))}[z = none] =
      Pr{let z ← P}[bad z.1 z.2] := by
    unfold P
    refine prEvent_bind_congr _ _ _ _ _ (fun a => ?_)
    refine prEvent_bind_congr _ _ _ _ _ (fun m => ?_)
    have f : (($ᵗ FieldWord) >>= fun b => pure ((w.remask m).emit a b)) =
        ((w.remask m).emit a) <$> ($ᵗ FieldWord) := by
      simp only [map_eq_bind_pure_comp, Function.comp_def]
    rw [f,prEvent_map]
    exact point _ _ _ _ (fun b => (w.remask m).emit_none a b)
  rw [hh]
  have he (a : FieldWord) : (($ᵗ M) >>= fun m => pure (m,a)) = (·,a) <$> ($ᵗ M) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  refine (prEvent_le_prEvent_add_prEvent_and_not P (fun z => bad z.1 z.2)
    (fun z => scalarAnswer z.2 = 0)).trans (add_le_add ?_ ?_)
  · unfold P
    refine le_trans (le_of_eq (prEvent_bind_congr _ _ (fun a => pure a) _
      (fun a => scalarAnswer a = 0) (fun a => ?_))) ?_
    · rw [he,prEvent_map]
      exact point _ _ _ _ (fun _ => Iff.rfl)
    · rw [bind_pure]
      exact bbsChallenge_zero_le
  · obtain ⟨x,rel⟩ := w.issued
    unfold P
    refine prEvent_bind_le_of_forall_le _ _ _ (fun a => ?_)
    rw [he,prEvent_map]
    by_cases hz : scalarAnswer a = 0
    · exact (le_of_eq ((prEvent_eq_zero_iff _ _).mpr (fun _ _ h => h.2 hz))).trans bot_le
    · exact (prEvent_mono _ _ (fun m => bad m a) (fun _ h => h.1)).trans
        (bbsResponse_zero_le w.stmt w.holder x rel commit w.r hz)

end Prepared
end DeviceBinding.BbsDate.Config

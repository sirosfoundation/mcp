-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ReplayTrace

/-! Provenance of each sibling in the retained first-accepting trial.
The three siblings need not be fields of a single second execution.
Each one is a proof from a genuine rerun at a changed answer in the
same frozen table. Its output is in the support of the original. -/

namespace DeviceBinding.SharpDate.Replay
open OracleComp OracleSpec Rewinding Star Socket Socket.Credential
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → PairSlot Chal)
  (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out)

theorem row_origin {r} (mem : r ∈ support (Trace.replay S κ q P))
    {o : Out} {π : ∀ i, Proof i} (pairs : r.1.2 = some (o,π)) :
    ∃ F ∈ support (fixedTape.eagerTable (posRun S P q)), ∃ c,
      r.1.1 = Trace.recover c (F c) ∧ o = (F c).out ∧
      ∀ i, ∃ j x, (F c).idx i = some j ∧ x ≠ c j ∧
        π i = S.proof i (F (Function.update c j x)).out := by
  rw [Trace.replay,support_eq_of_evalDistEq
    (ResetPolicy.attempt_eagerTable fixedTape (posRun S P q) _)] at mem
  simp only [Trace.on_table,mem_support_bind_iff] at mem
  obtain ⟨F,hF,c,_,hr⟩ := mem
  split at hr
  · rw [support_map] at hr
    obtain ⟨⟨rs,k⟩,h,rfl⟩ := hr
    cases rs with
    | none => simp at pairs
    | some rs =>
      simp only [Option.map_some,Option.filter_some] at pairs
      split at pairs
      · have eq := Prod.mk.inj (Option.some.inj pairs)
        refine ⟨F,hF,c,rfl,eq.1.symm,?_⟩
        intro i
        obtain ⟨k',z,hz,hzi⟩ := untilFail_sound F _ 1 h rs rfl i
        obtain ⟨j,hj,hx,hx',_,_⟩ := roundAt_sound F _ _ c (F c) i k' hz
          (x := (rs i).1) (a := (rs i).2) hzi
        refine ⟨j,(rs i).1,hj,hx,?_⟩
        rw [← hx',← eq.2]
      · contradiction
  · simp at hr
    subst r
    contradiction

theorem row_supported {F} (hF : F ∈ support (fixedTape.eagerTable (posRun S P q)))
    (c : Fin (q+m) → Chal) :
    ∃ r ∈ support (Trace.replay S κ q P), r.1.1.1 = (F c).out := by
  have hc : F c ∈ support (posRun S P q c) := by
    rw [← support_eq_of_evalDistEq (eagerTable_entry S P q c),support_map]
    exact ⟨F,hF,rfl⟩
  have he : Trace.recover c (F c) ∈ support
      ((fun r => r.1.1) <$> Trace.replay S κ q P) := by
    rw [support_eq_of_evalDistEq (Trace.first_law S κ q P),mem_support_bind_iff]
    refine ⟨c,by simp [support_uniformSample],?_⟩
    rw [support_map]
    exact ⟨_,hc,rfl⟩
  rw [support_map] at he
  obtain ⟨r,h,eq⟩ := he
  exact ⟨r,h,congrArg Prod.fst eq⟩

theorem sibling_supported {r} (mem : r ∈ support (Trace.replay S κ q P))
    {o : Out} {π : ∀ i, Proof i} (pairs : r.1.2 = some (o,π)) (i : Fin m) :
    ∃ y ∈ support (Trace.replay S κ q P), π i = S.proof i y.1.1.1 := by
  obtain ⟨_,hF,c,_,_,replayed⟩ := row_origin S κ q P mem pairs
  obtain ⟨j,x,_,_,he⟩ := replayed i
  obtain ⟨y,hy,eq⟩ := row_supported S κ q P hF (Function.update c j x)
  exact ⟨y,hy,by rw [eq,he]⟩

end DeviceBinding.SharpDate.Replay

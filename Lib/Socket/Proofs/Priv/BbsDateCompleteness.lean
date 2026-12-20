-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateProfileRawZK

/-! # Correctness of successful raw BBS proofs -/

open OracleComp OracleSpec ENNReal
open Star

namespace Socket.BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ} [SampleableType F] [SampleableType (Nonzero F)] [DecidableEq F]

/-- Every returned response verifies under the challenge that generated it. -/
theorem compact_accepts_response (s : Statement F G G₂ u) (w : Witness F G u) (hw : Related s w)
    (t : Tape F u) (c : F) (z : Scalars F u)
    (hz : finalize s (first s w t) c (responses w t c) = some z) :
    Profile.coreFS.accepts s ((entry (G₂ := G₂)).toProof (first s w t) c z) c = true ∧
      Profile.coreFS.firstMsg s ((entry (G₂ := G₂)).toProof (first s w t) c z) = first s w t := by
  classical
  unfold finalize at hz
  split at hz
  next ha =>
    cases hz
    have hr := recoverFirst_responses s w hw t c
    have hb : (first s w t).Bbar = w.x • (first s w t).Abar := (congrArg First.Bbar hr).symm
    have hverify : Profile.coreFS.firstMsg s ((entry (G₂ := G₂)).toProof (first s w t) c (responses w t c)) =
        first s w t := by
      change recoverFirst s (first s w t).Abar (first s w t).Bbar (first s w t).D c
        (responses w t c) = first s w t
      rw [hb]
      exact hr
    refine ⟨?_, hverify⟩
    simp only [CompactFS.accepts, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · change decide (Accepts s
          (Profile.coreFS.firstMsg s ((entry (G₂ := G₂)).toProof (first s w t) c (responses w t c)))
          c (responses w t c) ∧ ∃ x : F, x • s.bp₂ = s.pk ∧
          (first s w t).Bbar = x • (first s w t).Abar) = true
      rw [hverify]
      exact decide_eq_true ⟨ha, ⟨w.x, hw.key_eq, hb⟩⟩
    · exact decide_eq_true rfl
  next _ => contradiction

omit [SampleableType (Nonzero F)] [DecidableEq F] in
private theorem rawPrepare_first (s : Statement F G G₂ u) (w : Witness F G u) (a : First G) (t : Tape F u)
    (h : some (a, t) ∈ support (rawPrepare s w)) : a = first s w t := by
  unfold rawPrepare at h
  obtain ⟨r, _, h⟩ := (mem_support_bind_iff _ _ _).mp h
  split at h
  · obtain ⟨m, _, hm⟩ := (mem_support_bind_iff _ _ _).mp h
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hm
    rw [hm.1, hm.2]
  · simp at h

variable {H : Type}

/-- If the raw four-attempt holder returns a proof, it is accepted by compact verification
with the same fixed challenge oracle, including if earlier attempts fail. -/
theorem rawProve_accepts (s : Statement F G G₂ u) (w : Witness F G u) (hw : Related s w)
    (hashIn : Statement F G G₂ u → First G → H) (f : H → F)
    (π : Proof F G u) (hπ : some π ∈ support (simulateQ (fnImpl f) (rawProve hashIn s w))) :
    Profile.coreFS.accepts s π (f (hashIn s (Profile.coreFS.firstMsg s π))) = true := by
  unfold rawProve at hπ
  generalize (entry (F := F) (G := G) (G₂ := G₂) (u := u)).tries = n at hπ
  induction n with
  | zero => simp [EntryProver.fsRunPrepared] at hπ
  | succ n ih =>
    simp only [EntryProver.fsRunPrepared, simulateQ_bind, fnImpl_liftComp,
      mem_support_bind_iff] at hπ
    obtain ⟨r, hr, hπ⟩ := hπ
    cases r with
    | none => exact ih hπ
    | some x =>
      obtain ⟨a, t⟩ := x
      obtain rfl := rawPrepare_first s w a t hr
      rw [simulateQ_bind, simulateQ_spec_query] at hπ
      simp only [fnImpl, pure_bind, simulateQ_bind, fnImpl_liftComp, entry] at hπ
      let c := f (hashIn s (first s w t))
      by_cases hn : finalize s (first s w t) c (responses w t c) = none
      · simp only [c] at hn
        rw [hn] at hπ
        exact ih hπ
      · cases hp : finalize s (first s w t) c (responses w t c) with
        | none => exact (hn hp).elim
        | some z =>
          have ha := compact_accepts_response s w hw t c z hp
          simp only [c] at hp
          rw [hp, simulateQ_pure, support_pure, Set.mem_singleton_iff,
            Option.some.injEq] at hπ
          rw [hπ]
          have he : Profile.coreFS.firstMsg s ((entry (G₂ := G₂)).toProof (first s w t) c z) = first s w t := ha.2
          change Profile.coreFS.accepts s ((entry (G₂ := G₂)).toProof (first s w t) c z)
            (f (hashIn s (Profile.coreFS.firstMsg s ((entry (G₂ := G₂)).toProof (first s w t) c z)))) = true
          rw [he]
          exact ha.1

end Socket.BbsDate

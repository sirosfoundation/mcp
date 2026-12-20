-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningAuthentication

namespace DeviceBinding.Signing

open OracleComp OracleSpec Rewinding Star

/-- Preserve the actual base run, the raw extraction result and the two
signing log snapshots. The outer option records callback-budget exhaustion. -/
structure ObservedFirstAccepting (F Msg Chal Out : Type) (m q : ℕ) (Proof : Fin m → Type) where
  centre : Fin (q + m) → Chal
  primary : RunOut m q Out
  scheduled : Option (Option (Out × ((i : Fin m) → Proof i)))
  originalLog : Log F Msg
  allLog : Log F Msg
  runs : ℕ

namespace ObservedFirstAccepting

variable {F Msg Chal Out Point : Type} {m q : ℕ} {Proof : Fin m → Type}

def raw (r : ObservedFirstAccepting F Msg Chal Out m q Proof) :
    Option (Out × ((i : Fin m) → Proof i)) :=
  r.scheduled.join

def late (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget Point Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (r : ObservedFirstAccepting F Msg Chal Out m q Proof) : LateOutcome F Point Msg :=
  ⟨target r.centre r.primary, r.scheduled.bind recover, r.originalLog, r.allLog⟩

theorem late_signature_of_raw_some
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget Point Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (r : ObservedFirstAccepting F Msg Chal Out m q Proof) (o : Out)
    (π₂ : (i : Fin m) → Proof i) (hRaw : r.raw = some (o, π₂)) :
    (r.late target recover).signature = recover (some (o, π₂)) := by
  cases h : r.scheduled <;> simp [raw, h] at hRaw
  simp [late, h, hRaw]

end ObservedFirstAccepting

section CallbackSupport

variable {F Msg Memo Key Answer A : Type}

/-- Executing callbacks with any live simulation can only return outputs
supported by the unchanged lookup algorithm. -/
theorem runLookupCallbacks_supported
    (draw : (n : ℕ) → LivePassM F Msg Memo (Fin (n + 1)))
    (pass : Key → LivePassM F Msg Memo Answer)
    (pc : OracleComp (unifSpec + rerunSpec Key Answer) A) :
    ∀ (fuel count : ℕ) (st : Memo × Log F Msg) (z : (Option A × ℕ) × (Memo × Log F Msg)) (a : A),
      z ∈ support ((lookupCursor draw pc >>= fun cursor =>
        runLookupCallbacks draw pass fuel cursor count).run st) →
      z.1.1 = some a → a ∈ support pc := by
  induction pc using OracleComp.inductionOn with
  | pure output =>
      intro fuel count st z a hz ha
      simp only [lookupCursor_pure, pure_bind] at hz
      have hrun : (runLookupCallbacks draw pass fuel (.done output) count).run st =
          pure ((some output, count), st) := by
        cases fuel <;> rfl
      rw [hrun, support_pure, Set.mem_singleton_iff] at hz
      subst z
      have he : output = a := Option.some.inj ha
      subst a
      simp
  | query_bind q next ih =>
      intro fuel count st z a hz ha
      cases q with
      | inl n =>
          rw [lookupCursor_coin, bind_assoc, StateT.run_bind] at hz
          obtain ⟨step, _, hs⟩ := (mem_support_bind_iff _ _ _).mp hz
          exact (mem_support_bind_iff _ _ _).mpr ⟨step.1, by simp,
            ih step.1 fuel count step.2 z a hs ha⟩
      | inr key =>
          rw [lookupCursor_pass, pure_bind] at hz
          cases fuel with
          | zero =>
              change z ∈ support (pure ((none, count), st) : ProbComp _) at hz
              rw [support_pure, Set.mem_singleton_iff] at hz
              subst z
              cases ha
          | succ fuel =>
              rw [runLookupCallbacks, StateT.run_bind] at hz
              obtain ⟨step, _, hs⟩ := (mem_support_bind_iff _ _ _).mp hz
              exact (mem_support_bind_iff _ _ _).mpr ⟨step.1, by simp,
                ih step.1 fuel (count + 1) step.2 z a hs ha⟩

end CallbackSupport

section Observed

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)
variable {F P Msg Memo : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]
variable (xModOrder : P → F) (G : P) (hash : Msg → F) (d : F)
variable (q horizon : ℕ)
variable (init : P → OracleComp (SigningSpec F Msg) Memo)
variable (pass : P → (Fin (q + m) → Chal) → Memo →
  OracleComp (SigningSpec F Msg) (RunOut m q Out × Memo))

/-- Execute the live state-threaded scheduler while retaining the base and
the signing logs even when extraction fails. -/
noncomputable def observedFirstAcceptingRun :
    ProbComp (ObservedFirstAccepting F Msg Chal Out m q Proof) := do
  let st ← (simulateQ (signingImpl xModOrder G hash d) (init (d • G))).run []
  let centre ← $ᵗ (Fin (q + m) → Chal)
  let (base, memo, originalLog) ← (livePass xModOrder G hash d pass centre).run st
  let cursor ← lookupCursor schedulerCoin (firstAcceptingAfterBase S κ q centre base)
  (fun r => ⟨centre, base, r.1.1, originalLog, r.2.2, r.1.2⟩) <$>
    (runLookupCallbacks livePassCoin (livePass xModOrder G hash d pass) horizon cursor 1).run
      (memo, originalLog)

/-- The direct interpretation of the unchanged frozen algorithm, including
the signing oracle's persistent state across complete prover passes. -/
noncomputable def directFirstAcceptingSignedRaw :
    ProbComp (Option (Out × ((i : Fin m) → Proof i)) × ℕ) := do
  let st ← (simulateQ (signingImpl xModOrder G hash d) (init (d • G))).run []
  Prod.fst <$> ((simulateQ (countLookupCallbacks livePassCoin (livePass xModOrder G hash d pass))
    (Socket.FirstAccepting.alg S κ q)).run 0).run st

theorem directFirstAcceptingSignedRaw_count :
    Prod.snd <$> directFirstAcceptingSignedRaw S κ xModOrder G hash d q init pass =
      directFirstAcceptingSignedCount xModOrder G hash d S κ q init pass := by
  simp only [directFirstAcceptingSignedRaw, directFirstAcceptingSignedCount, map_bind, Functor.map_map]

/-- Once the horizon covers the deterministic pass bound, the observed
raw extraction and count are exactly the direct frozen interpretation. -/
theorem observedFirstAccepting_raw (hHorizon : m * (Fintype.card Chal - 1) ≤ horizon) :
    (fun r => (r.raw, r.runs)) <$> observedFirstAcceptingRun S κ xModOrder G hash d q horizon init pass =
      directFirstAcceptingSignedRaw S κ xModOrder G hash d q init pass := by
  let alg := Socket.FirstAccepting.alg S κ q
  let runPass := livePass xModOrder G hash d pass
  have hb : IsQueryBoundP alg (fun query => query.isRight = true) (horizon + 1) :=
    (firstAccepting_passBudget S κ q).mono (by omega)
  unfold observedFirstAcceptingRun directFirstAcceptingSignedRaw
  simp only [map_bind, Functor.map_map]
  refine bind_congr fun ⟨memo, log⟩ => ?_
  have hSchedule := congrArg (fun (program : LivePassM F Msg Memo
      (Option (Option (Out × ((i : Fin m) → Proof i))) × ℕ)) =>
    (fun z => (z.1.1.join, z.1.2)) <$> program.run (memo, log))
    (runLookupCallbacks_eq livePassCoin runPass alg (horizon + 1) 0 hb)
  simp only [StateT.run_map, Functor.map_map, Option.join_some] at hSchedule
  change _ = Prod.fst <$> ((simulateQ (countLookupCallbacks livePassCoin runPass) alg).run 0).run
    (memo, log)
  rw [← hSchedule, show alg = _ from firstAccepting_alg_split S κ q]
  dsimp only [runPass, look]
  rw [livePass_firstLookup xModOrder G hash d pass ($ᵗ (Fin (q + m) → Chal))
    (fun centre => centre) (firstAcceptingAfterBase S κ q) horizon 0 memo log]
  simp [ObservedFirstAccepting.raw, map_bind]

/-- The selected late outcome and actual count are jointly the same as in
the checked cutoff coupling. Both computations use the same memoized passes. -/
theorem observedFirstAccepting_late_and_count
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F)) :
    (fun r => (r.late target recover, r.runs)) <$>
      observedFirstAcceptingRun S κ xModOrder G hash d q horizon init pass =
        directFirstAcceptingSignedJoint xModOrder G hash d S κ q horizon init pass target recover := by
  simp only [observedFirstAcceptingRun, directFirstAcceptingSignedJoint, map_bind,
    Functor.map_map, ObservedFirstAccepting.late]

theorem observedFirstAccepting_late
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (hHorizon : m * (Fintype.card Chal - 1) ≤ horizon) :
    (fun r => r.late target recover) <$> observedFirstAcceptingRun S κ xModOrder G hash d q horizon init pass =ᵈ
      lateReplayRun xModOrder G hash d (firstAcceptingSigningClient S κ q horizon init pass target recover) := by
  have h := (firstAcceptingSigningClient_joint_marginals xModOrder G hash d S κ q horizon
    init pass target recover hHorizon).1
  rw [← observedFirstAccepting_late_and_count S κ xModOrder G hash d q horizon init pass target recover] at h
  simpa only [Functor.map_map] using h

omit [SampleableType Chal] in
/-- The frozen post-base algorithm can only retain the original output as
its primary output. The compatibility postfilter merely decides retention. -/
theorem firstAcceptingAfterBase_keeps_base (centre : Fin (q + m) → Chal)
    (base : RunOut m q Out) (o : Out) (π₂ : (i : Fin m) → Proof i)
    (h : some (o, π₂) ∈ support (firstAcceptingAfterBase S κ q centre base)) :
    o = base.out := by
  by_cases hAcc : accRun S centre base = true
  · simp only [firstAcceptingAfterBase, hAcc, ite_true, pure_bind] at h
    obtain ⟨attempts, _, hOut⟩ := (mem_support_bind_iff _ _ _).mp h
    simp only [support_pure, Set.mem_singleton_iff] at hOut
    obtain ⟨trace, hFilter, hOutput⟩ := Option.map_eq_some_iff.mp hOut.symm
    obtain ⟨rs, _, hTrace⟩ := Option.map_eq_some_iff.mp (Option.filter_eq_some_iff.mp hFilter).1
    subst trace
    exact (congrArg Prod.fst hOutput).symm
  · simp [firstAcceptingAfterBase, hAcc] at h

/-- Every stored base output and original log come from one physical prover pass
on the stored centre, started from a supported initialization state. -/
theorem observedFirstAccepting_primary_supported
    (r : ObservedFirstAccepting F Msg Chal Out m q Proof)
    (hr : r ∈ support (observedFirstAcceptingRun S κ xModOrder G hash d q horizon init pass)) :
    ∃ start ∈ support ((simulateQ (signingImpl xModOrder G hash d) (init (d • G))).run []),
      ∃ memo, (r.primary, memo, r.originalLog) ∈
        support ((livePass xModOrder G hash d pass r.centre).run start) := by
  simp only [observedFirstAcceptingRun, mem_support_bind_iff, support_map, Set.mem_image] at hr
  obtain ⟨start, hStart, centre, _, ⟨base, memo, originalLog⟩, hPass, cursor, _, z, _, rfl⟩ := hr
  exact ⟨start, hStart, memo, hPass⟩

/-- On every supported successful observed extraction the raw result's base
output is the output of the actually observed primary prover pass. -/
theorem observedFirstAccepting_keeps_base (r : ObservedFirstAccepting F Msg Chal Out m q Proof)
    (hr : r ∈ support (observedFirstAcceptingRun S κ xModOrder G hash d q horizon init pass))
    (o : Out) (π₂ : (i : Fin m) → Proof i) (hRaw : r.raw = some (o, π₂)) :
    o = r.primary.out := by
  simp only [observedFirstAcceptingRun, mem_support_bind_iff, support_map, Set.mem_image] at hr
  obtain ⟨st, _, centre, _, ⟨base, memo, originalLog⟩, _, cursor, hCursor, z, hz, rfl⟩ := hr
  let pc := firstAcceptingAfterBase S κ q centre base
  have hCursorLive : (cursor, (memo, originalLog)) ∈
      support ((lookupCursor livePassCoin pc).run (memo, originalLog)) := by
    rw [livePassCursor_run, support_map, Set.mem_image]
    exact ⟨cursor, hCursor, rfl⟩
  have hFull : z ∈ support
      ((lookupCursor livePassCoin pc >>= fun c =>
        runLookupCallbacks livePassCoin (livePass xModOrder G hash d pass) horizon c 1).run
          (memo, originalLog)) := by
    rw [StateT.run_bind]
    exact (mem_support_bind_iff _ _ _).mpr ⟨(cursor, (memo, originalLog)), hCursorLive, hz⟩
  have hzSome : z.1.1 = some (some (o, π₂)) := by
    change z.1.1.join = some (o, π₂) at hRaw
    cases he : z.1.1 <;> simp_all
  exact firstAcceptingAfterBase_keeps_base S κ q centre base o π₂
    (runLookupCallbacks_supported livePassCoin (livePass xModOrder G hash d pass) pc
      horizon 1 (memo, originalLog) z _ hFull hzSome)

/-- When the target is read from the base's output alone, the successful raw
extraction fixes exactly that same target before any replay. -/
theorem observedFirstAccepting_keeps_target
    (targetOf : Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (r : ObservedFirstAccepting F Msg Chal Out m q Proof)
    (hr : r ∈ support (observedFirstAcceptingRun S κ xModOrder G hash d q horizon init pass))
    (o : Out) (π₂ : (i : Fin m) → Proof i) (hRaw : r.raw = some (o, π₂)) :
    (r.late (fun _ base => targetOf base.out) recover).target = targetOf o := by
  change targetOf r.primary.out = targetOf o
  rw [observedFirstAccepting_keeps_base S κ xModOrder G hash d q horizon init pass r hr o π₂ hRaw]

/-- The joint attempt used for the pointwise authentication split. -/
noncomputable def observedSigningAttempt
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F)) :
    ProbComp (LateOutcome F P Msg × ObservedFirstAccepting F Msg Chal Out m q Proof) :=
  (fun r => (r.late target recover, r)) <$>
    observedFirstAcceptingRun S κ xModOrder G hash d q horizon init pass

theorem observedSigningAttempt_full
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (hHorizon : m * (Fintype.card Chal - 1) ≤ horizon) :
    Prod.fst <$> observedSigningAttempt S κ xModOrder G hash d q horizon init pass target recover =ᵈ
      lateReplayRun xModOrder G hash d (firstAcceptingSigningClient S κ q horizon init pass target recover) := by
  simpa only [observedSigningAttempt, Functor.map_map] using
    observedFirstAccepting_late S κ xModOrder G hash d q horizon init pass target recover hHorizon

theorem observedSigningAttempt_raw
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (hHorizon : m * (Fintype.card Chal - 1) ≤ horizon) :
    (fun z => (z.2.raw, z.2.runs)) <$>
      observedSigningAttempt S κ xModOrder G hash d q horizon init pass target recover =
        directFirstAcceptingSignedRaw S κ xModOrder G hash d q init pass := by
  simpa only [observedSigningAttempt, Functor.map_map] using
    observedFirstAccepting_raw S κ xModOrder G hash d q horizon init pass hHorizon

theorem observedSigningAttempt_supported
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget P Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (z : LateOutcome F P Msg × ObservedFirstAccepting F Msg Chal Out m q Proof)
    (hz : z ∈ support (observedSigningAttempt S κ xModOrder G hash d q horizon init pass target recover)) :
    z.1 = z.2.late target recover ∧
      z.2 ∈ support (observedFirstAcceptingRun S κ xModOrder G hash d q horizon init pass) := by
  simp only [observedSigningAttempt, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨rfl, hr⟩

end Observed
end DeviceBinding.Signing

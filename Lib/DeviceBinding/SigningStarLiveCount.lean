-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningStarClient

namespace DeviceBinding.Signing

open OracleComp OracleSpec Rewinding Star

variable {F P Msg Key Answer Out Memo : Type} [Field F] [AddCommGroup P] [Module F P] [Fintype F]
variable (xModOrder : P → F) (G : P) (hash : Msg → F) (d : F)
variable (pass : P → Key → Memo → OracleComp (SigningSpec F Msg) (Answer × Memo))
variable (recover : Out → Option (Signature F))

/-- The signer log and prover memo are carried through the pass interpreter. -/
abbrev LivePassM (F Msg Memo : Type) := StateT (Memo × Log F Msg) ProbComp

def livePassCoin (n : ℕ) : LivePassM F Msg Memo (Fin (n + 1)) :=
  fun st => (fun coin => (coin, st)) <$> schedulerCoin n

noncomputable def livePass (key : Key) : LivePassM F Msg Memo Answer :=
  fun st => (fun z => (z.1.1, z.1.2, z.2)) <$>
    (simulateQ (signingImpl xModOrder G hash d) (pass (d • G) key st.1)).run st.2

private theorem signingCursor_run (pc : OracleComp (unifSpec + rerunSpec Key Answer) Out)
    (log : Log F Msg) :
    (simulateQ (signingImpl xModOrder G hash d)
      (lookupCursor (signingScheduleCoin (F := F) (Msg := Msg)) pc)).run log =
      (fun cursor => (cursor, log)) <$> lookupCursor schedulerCoin pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q next ih =>
      cases q with
      | inl n =>
          rw [lookupCursor_coin, lookupCursor_coin, simulateQ_bind, StateT.run_bind]
          change (signingImpl xModOrder G hash d (.inl n)).run log >>= _ = _
          rw [signingCoins_run]
          change (((fun coin => (coin, log)) <$> schedulerCoin n) >>= fun p =>
            (simulateQ (signingImpl xModOrder G hash d) (lookupCursor signingScheduleCoin (next p.1))).run p.2) = _
          rw [bind_map_left, map_bind]
          exact bind_congr fun coin => ih coin
      | inr key =>
          rw [lookupCursor_pass, lookupCursor_pass]
          simp

omit [Field F] [Fintype F] in
/-- Scheduler coins preserve the live memo and log while finding the next lookup. -/
theorem livePassCursor_run (pc : OracleComp (unifSpec + rerunSpec Key Answer) Out)
    (st : Memo × Log F Msg) :
    (lookupCursor livePassCoin pc).run st =
      (fun cursor => (cursor, st)) <$> lookupCursor schedulerCoin pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q next ih =>
      cases q with
      | inl n =>
          rw [lookupCursor_coin, lookupCursor_coin, StateT.run_bind, map_bind]
          change ((fun coin => (coin, st)) <$> schedulerCoin n) >>= _ = _
          rw [bind_map_left]
          exact bind_congr fun coin => ih coin
      | inr key =>
          rw [lookupCursor_pass, lookupCursor_pass]
          simp

private noncomputable def liveCursorStep (st : SigningCursorState Key Answer Out Memo)
    (log : Log F Msg) :=
  (simulateQ (signingImpl xModOrder G hash d)
    (signingCursorNext pass recover (d • G) st)).run log

private def cursorReply (recover : Out → Option (Signature F)) (memo : Memo) :
    LookupCursor Key Answer Out →
      Option (SigningCursorState Key Answer Out Memo ⊕ Signature F)
  | .done out => (recover out).map Sum.inr
  | .pending key resume => some (.inl (memo, .pending key resume))

private theorem liveCursorStep_pending (key : Key)
    (resume : Answer → OracleComp (unifSpec + rerunSpec Key Answer) Out)
    (memo : Memo) (log : Log F Msg) :
    liveCursorStep xModOrder G hash d pass recover (memo, .pending key resume) log =
      (do
        let z ← (livePass xModOrder G hash d pass key).run (memo, log)
        let cursor ← lookupCursor schedulerCoin (resume z.1)
        pure (cursorReply recover z.2.1 cursor, z.2.2)) := by
  simp only [liveCursorStep, signingCursorNext, simulateQ_bind, StateT.run_bind]
  simp only [livePass, StateT.run, bind_map_left]
  refine bind_congr fun ⟨⟨answer, memo'⟩, log'⟩ => ?_
  change ((simulateQ (signingImpl xModOrder G hash d)
    (lookupCursor signingScheduleCoin (resume answer))).run log' >>= _) = _
  rw [signingCursor_run xModOrder G hash d, bind_map_left]
  refine bind_congr fun cursor => ?_
  cases cursor <;> simp [cursorReply] <;> rfl

/-- Preserve the extracted signature, unreset signer log, and actual count
at the end of the continuation. -/
noncomputable def liveCursorResult (fuel : ℕ) (st : SigningCursorState Key Answer Out Memo)
    (log : Log F Msg) : ProbComp ((Option (Signature F) × Log F Msg) × ℕ) :=
  match st.2 with
  | .done out => pure ((recover out, log), 0)
  | .pending _ _ => countedLateReplays (liveCursorStep xModOrder G hash d pass recover) fuel st log

/-- The state-threaded scheduler and the late-signing client agree jointly on
the recovered signature, full signing log, and actual complete-pass count. -/
theorem liveCursorResult_eq (fuel count : ℕ) (cursor : LookupCursor Key Answer Out)
    (memo : Memo) (log : Log F Msg) :
    (fun z => (z.1, z.2 + count)) <$>
        liveCursorResult xModOrder G hash d pass recover fuel (memo, cursor) log =
      (fun z => ((z.1.1.bind recover, z.2.2), z.1.2)) <$>
        (runLookupCallbacks livePassCoin (livePass xModOrder G hash d pass)
          fuel cursor count).run (memo, log) := by
  induction fuel generalizing count cursor memo log with
  | zero =>
      cases cursor <;> simp [liveCursorResult, countedLateReplays, runLookupCallbacks]
  | succ fuel ih =>
      cases cursor with
      | done out => simp [liveCursorResult, runLookupCallbacks]
      | pending key resume =>
          simp only [liveCursorResult, countedLateReplays,
            liveCursorStep_pending xModOrder G hash d pass recover, map_bind, bind_assoc]
          rw [runLookupCallbacks, StateT.run_bind]
          simp only [map_bind]
          refine bind_congr fun ⟨answer, memo', log'⟩ => ?_
          rw [StateT.run_bind, livePassCursor_run, bind_map_left, map_bind]
          refine bind_congr fun cursor => ?_
          cases cursor with
          | done out =>
              cases h : recover out <;> simp [cursorReply, h, runLookupCallbacks, Nat.add_comm]
          | pending key' resume' =>
              have add_pass (n : ℕ) : n + 1 + count = n + (count + 1) := by omega
              simpa [cursorReply, liveCursorResult, Functor.map_map, add_pass] using
                ih (count + 1) (.pending key' resume') memo' log'

/-- Count actual additional complete passes after the original pass. -/
noncomputable def liveCursorCount (fuel : ℕ) (st : SigningCursorState Key Answer Out Memo)
    (log : Log F Msg) : ProbComp ℕ :=
  Prod.snd <$> liveCursorResult xModOrder G hash d pass recover fuel st log

theorem liveCursorCount_eq (fuel count : ℕ) (cursor : LookupCursor Key Answer Out)
    (memo : Memo) (log : Log F Msg) :
    (fun n => n + count) <$>
        liveCursorCount xModOrder G hash d pass recover fuel (memo, cursor) log =
      (fun z => z.1.2) <$>
        (runLookupCallbacks livePassCoin (livePass xModOrder G hash d pass)
          fuel cursor count).run (memo, log) := by
  have he := congrArg (fun (prog : ProbComp ((Option (Signature F) × Log F Msg) × ℕ)) =>
    Prod.snd <$> prog) (liveCursorResult_eq xModOrder G hash d pass recover fuel count cursor memo log)
  simpa only [liveCursorCount, Functor.map_map] using he

section FirstLookup

/-- A coin-only prelude can be consumed before suspending at the first lookup. -/
theorem lookupCursor_liftCoins_bind {A : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (draw : (n : ℕ) → M (Fin (n + 1))) (coins : ProbComp A)
    (next : A → OracleComp (unifSpec + rerunSpec Key Answer) Out) :
    lookupCursor draw (liftComp coins (unifSpec + rerunSpec Key Answer) >>= next) =
      simulateQ draw coins >>= fun coin => lookupCursor draw (next coin) := by
  induction coins using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n rest ih =>
      rw [liftComp_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query, bind_assoc]
      change lookupCursor draw ((liftM (OracleSpec.query (spec := unifSpec + rerunSpec Key Answer)
          (.inl n))) >>= _) = _
      rw [lookupCursor_coin]
      exact bind_congr fun coin => ih coin

private theorem signing_liftCoins_run {A : Type} (pc : ProbComp A) (log : Log F Msg) :
    (simulateQ (signingImpl xModOrder G hash d) (liftComp pc (SigningSpec F Msg))).run log =
      (fun result => (result, log)) <$> pc := by
  let impl : QueryImpl (Msg →ₒ Option (Signature F)) (StateT (Log F Msg) ProbComp) :=
    fun message => signingImpl xModOrder G hash d (.inr message)
  have he : signingImpl xModOrder G hash d = coins (S := Log F Msg) + impl := by
    funext q
    cases q <;> rfl
  rw [he]
  change (simulateQ (coins (S := Log F Msg) + impl)
    (liftComp pc (unifSpec + (Msg →ₒ Option (Signature F))))).run log = _
  rw [QueryImpl.simulateQ_add_liftComp_left, coins_run_any]

omit [Field F] [Fintype F] in
private theorem livePassCoins_run {A : Type} (pc : ProbComp A) (st : Memo × Log F Msg) :
    (simulateQ livePassCoin pc).run st = (fun a => (a, st)) <$> pc :=
  coins_run_any pc st

/-- The unique first lookup is one complete live pass, after the coin-only prelude. -/
theorem livePass_firstLookup {A : Type}
    (c : ProbComp A) (makeKey : A → Key)
    (rest : A → Answer → OracleComp (unifSpec + rerunSpec Key Answer) Out)
    (fuel count : ℕ) (memo : Memo) (log : Log F Msg) :
    ((lookupCursor livePassCoin
      (liftComp c (unifSpec + rerunSpec Key Answer) >>= fun a =>
        liftM ((rerunSpec Key Answer).query (makeKey a)) >>= rest a)) >>= fun cursor =>
      runLookupCallbacks livePassCoin (livePass xModOrder G hash d pass) (fuel + 1) cursor count).run
          (memo, log) =
      (do
        let a ← c
        let (answer, memo', log') ← (livePass xModOrder G hash d pass (makeKey a)).run (memo, log)
        let cursor ← lookupCursor schedulerCoin (rest a answer)
        (runLookupCallbacks livePassCoin (livePass xModOrder G hash d pass) fuel cursor (count + 1)).run
          (memo', log')) := by
  rw [lookupCursor_liftCoins_bind, bind_assoc, StateT.run_bind, livePassCoins_run, bind_map_left]
  refine bind_congr fun a => ?_
  change ((lookupCursor livePassCoin
        (liftM (OracleSpec.query (spec := unifSpec + rerunSpec Key Answer) (.inr (makeKey a))) >>= rest a)) >>=
      fun cursor => runLookupCallbacks livePassCoin (livePass xModOrder G hash d pass)
        (fuel + 1) cursor count).run (memo, log) = _
  rw [lookupCursor_pass, pure_bind, runLookupCallbacks, StateT.run_bind]
  refine bind_congr fun ⟨answer, memo', log'⟩ => ?_
  rw [StateT.run_bind, livePassCursor_run, bind_map_left]

end FirstLookup

section FirstAccepting

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal DeviceOut : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal DeviceOut) (κ : Fin m → Socket.PairSlot Chal)

/-- Interpret the frozen extractor directly with one live prover-pass callback per
lookup, while keeping the signing log and prover memo threaded across passes. -/
noncomputable def directFirstAcceptingSignedCount (q : ℕ)
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (pass : P → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q DeviceOut × Memo)) : ProbComp ℕ := do
  let st ← (simulateQ (signingImpl xModOrder G hash d) (init (d • G))).run []
  (fun result => result.1.2) <$> ((simulateQ (countLookupCallbacks livePassCoin
    (livePass xModOrder G hash d pass)) (Socket.FirstAccepting.alg S κ q)).run 0).run st

/-- The actual run count of the capped-client construction with a full horizon
is the count of the untouched frozen algorithm interpreted with live passes. -/
theorem firstAcceptingSigningClient_count_eq (q horizon : ℕ)
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (pass : P → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q DeviceOut × Memo))
    (target : (Fin (q + m) → Chal) → RunOut m q DeviceOut → Option (LateTarget P Msg))
    (recover : Option (DeviceOut × ((i : Fin m) → Proof i)) → Option (Signature F))
    (hHorizon : m * (Fintype.card Chal - 1) ≤ horizon) :
    liveReplayCount xModOrder G hash d
        (firstAcceptingSigningClient S κ q horizon init pass target recover)
        (signingCursorFinished recover) (signingCursorNext pass recover) horizon =
      directFirstAcceptingSignedCount xModOrder G hash d S κ q init pass := by
  let algorithm := Socket.FirstAccepting.alg S κ q
  let runPass := livePass xModOrder G hash d pass
  have hb : IsQueryBoundP algorithm (fun query => query.isRight = true) (horizon + 1) :=
    (firstAccepting_passBudget S κ q).mono (by omega)
  have hSchedule (memo : Memo) (log : Log F Msg) :=
    congrArg (fun (prog : LivePassM F Msg Memo
        (Option (Option (DeviceOut × ((i : Fin m) → Proof i))) × ℕ)) =>
      (fun z => z.1.2) <$> prog.run (memo, log))
        (runLookupCallbacks_eq livePassCoin runPass algorithm (horizon + 1) 0 hb)
  unfold directFirstAcceptingSignedCount liveReplayCount firstAcceptingSigningClient signingCursorOriginal
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  refine bind_congr fun ⟨memo, log⟩ => ?_
  simp only [StateT.run_map, Functor.map_map] at hSchedule
  change _ = (fun z => z.1.2) <$>
    ((simulateQ (countLookupCallbacks livePassCoin runPass) algorithm).run 0).run (memo, log)
  rw [← hSchedule memo log, show algorithm = _ from firstAccepting_alg_split S κ q]
  dsimp only [runPass, look]
  rw [livePass_firstLookup xModOrder G hash d pass ($ᵗ (Fin (q + m) → Chal))
    (fun centre => centre) (firstAcceptingAfterBase S κ q) horizon 0 memo log]
  rw [signing_liftCoins_run xModOrder G hash d, bind_map_left, map_bind]
  refine bind_congr fun centre => ?_
  simp only [livePass, StateT.run, bind_map_left, map_bind]
  refine bind_congr fun ⟨⟨answer, memo'⟩, log'⟩ => ?_
  change ((simulateQ (signingImpl xModOrder G hash d)
    (lookupCursor signingScheduleCoin (firstAcceptingAfterBase S κ q centre answer))).run log' >>= _) = _
  rw [signingCursor_run xModOrder G hash d, bind_map_left]
  refine bind_congr fun cursor => ?_
  have he := liveCursorCount_eq xModOrder G hash d pass recover horizon 1 cursor memo' log'
  cases cursor with
  | done result =>
      simp [signingCursorFinished, runLookupCallbacks]
      rfl
  | pending key resume =>
      simp only [signingCursorFinished]
      change (countedLateReplays (liveCursorStep xModOrder G hash d pass recover)
        horizon (memo', .pending key resume) log' >>= _) = _
      simpa only [liveCursorCount, liveCursorResult, Functor.map_map, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, StateT.run, Nat.zero_add] using he

/-- The state-threaded scheduler with the original pass separated out so that
its public target and log snapshot survive even on unsuccessful extraction. -/
noncomputable def directFirstAcceptingSignedJoint (q horizon : ℕ)
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (pass : P → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q DeviceOut × Memo))
    (target : (Fin (q + m) → Chal) → RunOut m q DeviceOut → Option (LateTarget P Msg))
    (recover : Option (DeviceOut × ((i : Fin m) → Proof i)) → Option (Signature F)) :
    ProbComp (LateOutcome F P Msg × ℕ) := do
  let st ← (simulateQ (signingImpl xModOrder G hash d) (init (d • G))).run []
  let centre ← $ᵗ (Fin (q + m) → Chal)
  let (base, memo, originalLog) ← (livePass xModOrder G hash d pass centre).run st
  let cursor ← lookupCursor schedulerCoin (firstAcceptingAfterBase S κ q centre base)
  (fun r => (⟨target centre base, r.1.1.bind recover, originalLog, r.2.2⟩, r.1.2)) <$>
    (runLookupCallbacks livePassCoin (livePass xModOrder G hash d pass) horizon cursor 1).run
      (memo, originalLog)

/-- The original target, late signature, both signing logs, and count of the
coupled replay experiment have the joint law of the state-threaded scheduler. -/
theorem firstAcceptingSigningClient_joint_eq (q horizon : ℕ)
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (pass : P → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q DeviceOut × Memo))
    (target : (Fin (q + m) → Chal) → RunOut m q DeviceOut → Option (LateTarget P Msg))
    (recover : Option (DeviceOut × ((i : Fin m) → Proof i)) → Option (Signature F)) :
    (fun z => (z.1, z.2.2)) <$>
        liveReplayJoint xModOrder G hash d
          (firstAcceptingSigningClient S κ q horizon init pass target recover)
          (signingCursorFinished recover) (signingCursorNext pass recover) 0 horizon =
      directFirstAcceptingSignedJoint xModOrder G hash d S κ q horizon init pass target recover := by
  unfold directFirstAcceptingSignedJoint liveReplayJoint firstAcceptingSigningClient signingCursorOriginal
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, bind_assoc, pure_bind]
  refine bind_congr fun ⟨memo, log⟩ => ?_
  rw [signing_liftCoins_run xModOrder G hash d, bind_map_left]
  refine bind_congr fun centre => ?_
  simp only [livePass, StateT.run, bind_map_left]
  refine bind_congr fun ⟨⟨base, memo'⟩, log'⟩ => ?_
  change ((simulateQ (signingImpl xModOrder G hash d)
    (lookupCursor signingScheduleCoin (firstAcceptingAfterBase S κ q centre base))).run log' >>= _) = _
  rw [signingCursor_run xModOrder G hash d, bind_map_left]
  refine bind_congr fun cursor => ?_
  let pack := fun r : (Option (Signature F) × Log F Msg) × ℕ =>
    ((⟨target centre base, r.1.1, log', r.1.2⟩ : LateOutcome F P Msg), r.2)
  have he := congrArg (fun (prog : ProbComp ((Option (Signature F) × Log F Msg) × ℕ)) =>
      pack <$> prog) (liveCursorResult_eq xModOrder G hash d pass recover horizon 1 cursor memo' log')
  cases cursor with
  | done result =>
      simp [signingCursorFinished, runLookupCallbacks]
      rfl
  | pending key resume =>
      simp only [signingCursorFinished, jointLateReplays, map_bind, bind_map_left, map_pure]
      change (countedLateReplays (liveCursorStep xModOrder G hash d pass recover)
        horizon (memo', .pending key resume) log' >>= _) = _
      simpa only [liveCursorResult, Functor.map_map, map_eq_bind_pure_comp, Function.comp_def,
        StateT.run, pack, bind_assoc, pure_bind] using he

/-- The state-threaded scheduler carries the game's outcome and the direct
counted interpretation as its two marginals. -/
theorem firstAcceptingSigningClient_joint_marginals (q horizon : ℕ)
    (init : P → OracleComp (SigningSpec F Msg) Memo)
    (pass : P → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q DeviceOut × Memo))
    (target : (Fin (q + m) → Chal) → RunOut m q DeviceOut → Option (LateTarget P Msg))
    (recover : Option (DeviceOut × ((i : Fin m) → Proof i)) → Option (Signature F))
    (hHorizon : m * (Fintype.card Chal - 1) ≤ horizon) :
    let full := firstAcceptingSigningClient S κ q horizon init pass target recover
    let joint := directFirstAcceptingSignedJoint xModOrder G hash d S κ q horizon init pass target recover
    (Prod.fst <$> joint =ᵈ lateReplayRun xModOrder G hash d full) ∧
      (Prod.snd <$> joint =ᵈ directFirstAcceptingSignedCount xModOrder G hash d S κ q init pass) := by
  dsimp only
  rw [← firstAcceptingSigningClient_joint_eq xModOrder G hash d S κ q horizon init pass target recover]
  let full := firstAcceptingSigningClient S κ q horizon init pass target recover
  let hc := liveReplayCutoffCoupling xModOrder G hash d full
    (signingCursorFinished recover) (signingCursorNext pass recover) 0 horizon
  simp only [Functor.map_map]
  constructor
  · exact hc.fullLaw
  · refine hc.countLaw.trans ?_
    simpa only [Nat.add_zero] using (show
      liveReplayCount xModOrder G hash d full (signingCursorFinished recover)
        (signingCursorNext pass recover) horizon =ᵈ
      directFirstAcceptingSignedCount xModOrder G hash d S κ q init pass by
        rw [firstAcceptingSigningClient_count_eq xModOrder G hash d S κ q horizon init pass target recover hHorizon])

end FirstAccepting
end DeviceBinding.Signing

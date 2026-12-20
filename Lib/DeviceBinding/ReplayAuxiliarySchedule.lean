-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ReplayAuxiliary

/-! # Auxiliary checks between complete replay callbacks

The scheduler may read an extra port before deciding whether to reuse, resume,
or stop. Those reads do not count as complete replay passes.
-/

namespace DeviceBinding.Signing.ReplayAuxiliary

open OracleComp OracleSpec Star Rewinding

variable {E F Msg Key Answer Out Memo Point : Type} {Aux : OracleSpec E}

abbrev OpenSchedule (Key Answer : Type) (Aux : OracleSpec E) := (unifSpec + rerunSpec Key Answer) + Aux

/-- The outstanding continuation retains access to the extra port after each
completed pass. -/
inductive OpenCursor (Key Answer Out : Type) (Aux : OracleSpec E) where
  | done (output : Out)
  | pending (key : Key) (resume : Answer → OracleComp (OpenSchedule Key Answer Aux) Out)

/-- Freeze the extra decisions in a suspended continuation while retaining its
exact outstanding lookup key. -/
def OpenCursor.fixed (answers : (t : Aux.Domain) → Aux.Range t) :
    OpenCursor Key Answer Out Aux → LookupCursor Key Answer Out
  | .done out => .done out
  | .pending key resume => .pending key fun reply => simulateQ (resolve answers) (resume reply)

/-- Read private schedule coins and auxiliary replies before the next complete
pass. The next positional challenge vector is still selected by the original
scheduler computation. -/
def openLookupCursor : OracleComp (OpenSchedule Key Answer Aux) Out →
    OracleComp (SigningSpec F Msg + Aux) (OpenCursor Key Answer Out Aux)
  | .pure out => pure (.done out)
  | .liftBind (.inl (.inl n)) resume =>
      embed (Signing.signingScheduleCoin (F := F) (Msg := Msg) n) >>= fun coin => openLookupCursor (resume coin)
  | .liftBind (.inl (.inr key)) resume => pure (.pending key resume)
  | .liftBind (.inr e) resume =>
      ((SigningSpec F Msg + Aux).query (.inr e) : OracleComp (SigningSpec F Msg + Aux) _) >>=
        fun answer => openLookupCursor (resume answer)

/-- Resolve all auxiliary reads so far and the suspended continuation. This is
exactly the old scheduler under the same fixed replies and same private coins. -/
theorem openLookupCursor_fixed (answers : (t : Aux.Domain) → Aux.Range t)
    (P : OracleComp (OpenSchedule Key Answer Aux) Out) :
    OpenCursor.fixed answers <$> simulateQ (resolve answers) (openLookupCursor (F := F) (Msg := Msg) P) =
      lookupCursor (Signing.signingScheduleCoin (F := F) (Msg := Msg)) (simulateQ (resolve answers) P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    rcases t with (n | key) | e
    · change OpenCursor.fixed answers <$> simulateQ (resolve answers)
        (embed (Signing.signingScheduleCoin n) >>= fun coin => openLookupCursor (next coin)) = _
      simp only [simulateQ_bind, resolve, simulateQ_spec_query, resolve_embed, map_bind]
      exact bind_congr ih
    · change OpenCursor.fixed answers <$> simulateQ (resolve answers) (pure (.pending key next)) = _
      simp only [simulateQ_bind, resolve, simulateQ_spec_query, simulateQ_pure, map_pure, OpenCursor.fixed]
      rfl
    · change OpenCursor.fixed answers <$> simulateQ (resolve answers)
        (((SigningSpec F Msg + Aux).query (.inr e) : OracleComp (SigningSpec F Msg + Aux) _) >>=
          fun reply => openLookupCursor (next reply)) = _
      simp only [simulateQ_bind, resolve, simulateQ_spec_query, pure_bind]
      exact ih (answers e)

section Callback

variable {F Msg Key Answer Out Memo Point : Type}

abbrev OpenState (Memo Key Answer Out : Type) (Aux : OracleSpec E) := Memo × OpenCursor Key Answer Out Aux

/-- The extra-facing original phase performs exactly one complete pass and
records its target before scheduling any subsequent pass. -/
def openOriginal (init : Point → OracleComp (SigningSpec F Msg + Aux) Memo)
    (centre : OracleComp (SigningSpec F Msg + Aux) Key)
    (pass : Point → Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (target : Key → Answer → Option (LateTarget Point Msg))
    (rest : Key → Answer → OracleComp (OpenSchedule Key Answer Aux) Out) (Q : Point) :
    OracleComp (SigningSpec F Msg + Aux) (Option (LateTarget Point Msg) × OpenState Memo Key Answer Out Aux) := do
  let memo ← init Q
  let key ← centre
  let (out, memo) ← pass Q key memo
  let cursor ← openLookupCursor (rest key out)
  pure (target key out, (memo, cursor))

/-- Project the suspended continuation without changing the original target,
public challenge vector, randomized tape or signing memo. -/
def projectOriginal (answers : (t : Aux.Domain) → Aux.Range t) :
    Option (LateTarget Point Msg) × OpenState Memo Key Answer Out Aux →
      Option (LateTarget Point Msg) × SigningCursorState Key Answer Out Memo :=
  fun z => (z.1, z.2.1, z.2.2.fixed answers)

theorem openOriginal_fixed (answers : (t : Aux.Domain) → Aux.Range t)
    (init : Point → OracleComp (SigningSpec F Msg + Aux) Memo)
    (centre : OracleComp (SigningSpec F Msg + Aux) Key)
    (pass : Point → Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (target : Key → Answer → Option (LateTarget Point Msg))
    (rest : Key → Answer → OracleComp (OpenSchedule Key Answer Aux) Out) (Q : Point) :
    projectOriginal answers <$> simulateQ (resolve answers) (openOriginal init centre pass target rest Q) =
      signingCursorOriginal (fun Q => simulateQ (resolve answers) (init Q)) (simulateQ (resolve answers) centre)
        (fun Q key memo => simulateQ (resolve answers) (pass Q key memo)) target
        (fun key out => simulateQ (resolve answers) (rest key out)) Q := by
  simp only [openOriginal, signingCursorOriginal, simulateQ_bind, map_bind, simulateQ_pure, map_pure, projectOriginal]
  refine bind_congr fun memo => bind_congr fun key => bind_congr fun z => ?_
  rw [← openLookupCursor_fixed, bind_map_left]

/-- At most `fuel` further complete passes. An already finished schedule can
compute recovery without spending a pass, including after the last callback. -/
def openCapped (pass : Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (recover : Out → OracleComp (SigningSpec F Msg + Aux) (Option (Signature F))) :
    Nat → OpenState Memo Key Answer Out Aux → OracleComp (SigningSpec F Msg + Aux) (Option (Signature F))
  | _, (_, .done out) => recover out
  | 0, (_, .pending ..) => pure none
  | fuel + 1, (memo, .pending key resume) => do
      let (out, memo) ← pass key memo
      let cursor ← openLookupCursor (resume out)
      openCapped pass recover fuel (memo, cursor)

private def standardCapped (pass : Key → Memo → OracleComp (SigningSpec F Msg) (Answer × Memo))
    (recover : Out → Option (Signature F)) :
    Nat → SigningCursorState Key Answer Out Memo → OracleComp (SigningSpec F Msg) (Option (Signature F))
  | _, (_, .done out) => pure (recover out)
  | 0, (_, .pending ..) => pure none
  | fuel + 1, (memo, .pending key resume) => do
      let (out, memo) ← pass key memo
      let cursor ← lookupCursor signingScheduleCoin (resume out)
      standardCapped pass recover fuel (memo, cursor)

private theorem standardCapped_eq (pass : Key → Memo → OracleComp (SigningSpec F Msg) (Answer × Memo))
    (recover : Out → Option (Signature F)) (T : Nat) (st : SigningCursorState Key Answer Out Memo) :
    standardCapped pass recover T st =
      match signingCursorFinished recover st with
      | some done => pure done
      | none => cappedLateReplays (signingCursorNext (fun _ : Unit => pass) recover ()) T st := by
  induction T generalizing st with
  | zero =>
    rcases st with ⟨memo, cursor⟩
    cases cursor <;> rfl
  | succ T ih =>
    rcases st with ⟨memo, cursor⟩
    cases cursor with
    | done _ => rfl
    | pending key resume =>
      simp only [standardCapped, signingCursorFinished, cappedLateReplays, signingCursorNext, bind_assoc]
      refine bind_congr fun z => bind_congr fun next => ?_
      cases next with
      | pending key resume => simpa only [pure_bind, signingCursorFinished] using ih (z.2, .pending key resume)
      | done out => cases h : recover out <;> simp [h, standardCapped]

/-- After resolving the decisions and recovery, each callback and the cap are
exactly those of the ordinary first-accepting client. -/
theorem openCapped_fixed (answers : (t : Aux.Domain) → Aux.Range t)
    (pass : Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (recover : Out → OracleComp (SigningSpec F Msg + Aux) (Option (Signature F)))
    (recovered : Out → Option (Signature F))
    (hRecover : ∀ o, simulateQ (resolve answers) (recover o) = pure (recovered o))
    (T : Nat) (st : OpenState Memo Key Answer Out Aux) :
    let fixed := (st.1, st.2.fixed answers)
    simulateQ (resolve answers) (openCapped pass recover T st) =
      match signingCursorFinished recovered fixed with
      | some done => pure done
      | none => cappedLateReplays (signingCursorNext (fun _ : Unit => fun key memo =>
          simulateQ (resolve answers) (pass key memo)) recovered ()) T fixed := by
  dsimp only
  rw [← standardCapped_eq]
  induction T generalizing st with
  | zero =>
    rcases st with ⟨memo, cursor⟩
    cases cursor <;> simp [openCapped, standardCapped, OpenCursor.fixed, hRecover]
  | succ T ih =>
    rcases st with ⟨memo, cursor⟩
    cases cursor with
    | done out => exact hRecover out
    | pending key resume =>
      simp only [openCapped, standardCapped, OpenCursor.fixed, simulateQ_bind]
      refine bind_congr fun z => ?_
      rw [← openLookupCursor_fixed, bind_map_left]
      exact bind_congr fun next => ih (z.2, next)

end Callback

section Rounds

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal]
variable {positions slots : Nat}
variable {R : Type}

private theorem resolve_collect {C W : Type}
    (answers : (t : Aux.Domain) → Aux.Range t)
    (coin : (n : Nat) → OracleComp (OpenSchedule Key Answer Aux) (Fin (n + 1)))
    (child : C → OracleComp (OpenSchedule Key Answer Aux) (Option W))
    (want : Nat) (pool : List C) :
    simulateQ (resolve answers) (collectChildren coin child want pool) =
      collectChildren (fun n => simulateQ (resolve answers) (coin n))
        (fun x => simulateQ (resolve answers) (child x)) want pool := by
  induction len : pool.length using Nat.strong_induction_on generalizing pool want with
  | ind limit ih =>
    cases want with
    | zero => simp
    | succ want =>
      cases pool with
      | nil => simp
      | cons c cs =>
        rw [collectChildren_cons, collectChildren_cons]
        simp only [simulateQ_bind]
        apply bind_congr
        intro j
        apply bind_congr
        intro found
        have hj : (j : Nat) < (c :: cs).length := by simpa using j.isLt
        have shorter : ((c :: cs).eraseIdx j).length < limit := by
          rw [List.length_eraseIdx_of_lt hj]
          omega
        cases found with
        | none => exact ih _ shorter _ _ rfl
        | some w => rw [simulateQ_map, ih _ shorter _ _ rfl]

private theorem resolve_untilFail {W : Type} (answers : (t : Aux.Domain) → Aux.Range t)
    {n : Nat} (round : Fin n → OracleComp (OpenSchedule Key Answer Aux) (Option W)) :
    simulateQ (resolve answers) (untilFail round) =
      untilFail fun i => simulateQ (resolve answers) (round i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [untilFail, simulateQ_bind]
    apply bind_congr
    intro result
    cases result with
    | none => rfl
    | some w => rw [simulateQ_map, ih]

/-- Use the same positions and without-replacement pool. Only the test of a
returned child can read the extra port. -/
noncomputable def openRoundAt
    (idx : Fin slots → R → Option (Fin positions))
    (ver : Fin slots → R → Chal → OracleComp (OpenSchedule (Fin positions → Chal) R Aux) Bool)
    (centre : Fin positions → Chal) (base : R) (i : Fin slots) :
    OracleComp (OpenSchedule (Fin positions → Chal) R Aux) (Option (Chal × R)) :=
  match idx i base with
  | none => pure none
  | some j => List.head? <$> collectChildren
      (fun n => embed (liftM (unifSpec.query n) : OracleComp (LookupSpec positions Chal R) (Fin (n + 1))))
      (fun x => do
        let result ← embed (look (Function.update centre j x))
        let pass ← ver i result x
        pure (if idx i result = some j ∧ pass = true then some (x, result) else none))
      1 (pool (centre j))

/-- Fixing the extra replies recovers the exact original first-good-child
round, down to its private coin calls and complete replay vectors. -/
theorem openRoundAt_fixed (answers : (t : Aux.Domain) → Aux.Range t)
    (idx : Fin slots → R → Option (Fin positions))
    (ver : Fin slots → R → Chal → OracleComp (OpenSchedule (Fin positions → Chal) R Aux) Bool)
    (verFixed : Fin slots → R → Chal → Bool)
    (hVer : ∀ i out x, simulateQ (resolve answers) (ver i out x) = pure (verFixed i out x))
    (centre : Fin positions → Chal) (base : R) (i : Fin slots) :
    simulateQ (resolve answers) (openRoundAt idx ver centre base i) = roundAt idx verFixed centre base i := by
  unfold openRoundAt roundAt
  cases hidx : idx i base with
  | none => rfl
  | some j =>
    simp only [simulateQ_map, resolve_collect, resolve_embed, simulateQ_bind, hVer, pure_bind, simulateQ_pure]
    rfl

/-- Retain the real first-accepting schedule with the added ability to query a
port when checking the original and each complete replay result. -/
noncomputable def firstAcceptingOpen {Stmt Proof Commit : Fin slots → Type} {H : Type}
    (S : StarSetting slots Stmt Proof Commit H Chal Out) (κ : Fin slots → Socket.PairSlot Chal) (q : Nat)
    (acc : (Fin (q + slots) → Chal) → RunOut slots q Out →
      OracleComp (OpenSchedule (Fin (q + slots) → Chal) (RunOut slots q Out) Aux) Bool)
    (ver : Fin slots → RunOut slots q Out → Chal →
      OracleComp (OpenSchedule (Fin (q + slots) → Chal) (RunOut slots q Out) Aux) Bool)
    (centre : Fin (q + slots) → Chal) (base : RunOut slots q Out) :
    OracleComp (OpenSchedule (Fin (q + slots) → Chal) (RunOut slots q Out) Aux)
      (Option (Out × ((i : Fin slots) → Proof i))) := do
  let accepted ← acc centre base
  let retained ← if accepted then do
      let attempts ← untilFail (openRoundAt (fun i r => r.idx i) ver centre base)
      pure (attempts.map fun attempts => (centre, base, attempts))
    else pure none
  pure ((retained.filter (Socket.FirstAccepting.keep (fun i r => r.idx i) (fun i => (κ i).compat))).map (algOut S))

/-- Auxiliary checks resolve to the original scheduler when the fixed checks
and proof projection agree. -/
theorem firstAcceptingOpen_fixed {Stmt Proof Commit : Fin slots → Type} {H : Type} [SampleableType Chal]
    (answers : (t : Aux.Domain) → Aux.Range t)
    (S S' : StarSetting slots Stmt Proof Commit H Chal Out) (κ : Fin slots → Socket.PairSlot Chal) (q : Nat)
    (acc : (Fin (q + slots) → Chal) → RunOut slots q Out →
      OracleComp (OpenSchedule (Fin (q + slots) → Chal) (RunOut slots q Out) Aux) Bool)
    (ver : Fin slots → RunOut slots q Out → Chal →
      OracleComp (OpenSchedule (Fin (q + slots) → Chal) (RunOut slots q Out) Aux) Bool)
    (hAcc : ∀ c o, simulateQ (resolve answers) (acc c o) = pure (accRun S' c o))
    (hVer : ∀ i o x, simulateQ (resolve answers) (ver i o x) = pure (verRun S' i o x))
    (hProof : S.proof = S'.proof)
    (centre : Fin (q + slots) → Chal) (base : RunOut slots q Out) :
    simulateQ (resolve answers) (firstAcceptingOpen S κ q acc ver centre base) =
      firstAcceptingAfterBase S' κ q centre base := by
  unfold firstAcceptingOpen firstAcceptingAfterBase
  have hOut : algOut S (q := q) = algOut S' := by unfold algOut; rw [hProof]
  simp only [simulateQ_bind, hAcc, pure_bind]
  cases h : accRun S' centre base
  · simp [hOut]
  · simp only [↓reduceIte, simulateQ_bind, simulateQ_pure, resolve_untilFail,
      openRoundAt_fixed _ _ _ _ hVer, hOut]

end Rounds

end DeviceBinding.Signing.ReplayAuxiliary

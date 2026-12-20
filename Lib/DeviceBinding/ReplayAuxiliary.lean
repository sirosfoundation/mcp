-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningLiveTape

/-! # Transparent auxiliary requests during live replay

Auxiliary queries pass through positional public challenges, the private
random tape and the addressed signing cache. The caller chooses their
stateful interpretation on the outside of those three handlers. Fixing an
auxiliary answer table exactly recovers the original positional callback.
-/

namespace DeviceBinding.Signing.ReplayAuxiliary

open OracleComp OracleSpec Star Rewinding

variable {E U V Out σ : Type} {Aux : OracleSpec E} {Base : OracleSpec U} {Next : OracleSpec V}

/-- Use the left summand explicitly, including when the base interface is
itself a sum of several ports. -/
def embed (P : OracleComp Base Out) : OracleComp (Base + Aux) Out :=
  simulateQ (fun t => ((Base + Aux).query (.inl t) : OracleComp (Base + Aux) _)) P

/-- The extra port shares neither the inner handler's state nor its private
coin effects. Its replies still influence the caller's continuation. -/
def relay (handler : QueryImpl Base (StateT σ (OracleComp Next))) :
    QueryImpl (Base + Aux) (StateT σ (OracleComp (Next + Aux)))
  | .inl t => fun st => embed ((handler t).run st)
  | .inr e => StateT.lift ((Next + Aux).query (.inr e))

/-- Resolve an auxiliary port using a fixed response function, leaving base
queries at their original addresses. -/
def resolve (answers : (t : Aux.Domain) → Aux.Range t) : QueryImpl (Base + Aux) (OracleComp Base)
  | .inl t => Base.query t
  | .inr t => pure (answers t)

theorem resolve_embed (answers : (t : Aux.Domain) → Aux.Range t) (P : OracleComp Base Out) :
    simulateQ (resolve answers) (embed P) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [embed, simulateQ_bind, simulateQ_spec_query, resolve]
    exact bind_congr ih

/-- The auxiliary request is forwarded verbatim, without a change to the
positional state, private tape or memo state owned by the supplied handler. -/
theorem relay_aux (handler : QueryImpl Base (StateT σ (OracleComp Next)))
    (t : Aux.Domain) (st : σ) : (relay handler (.inr t)).run st =
      (fun a => (a, st)) <$> (liftM ((Next + Aux).query (.inr t)) : OracleComp (Next + Aux) _) := rfl

/-- A fixed auxiliary table commutes with a replay handler that forwards its
auxiliary queries. The equality retains the entire handler state. -/
theorem relay_fixed (handler : QueryImpl Base (StateT σ (OracleComp Next)))
    (answers : (t : Aux.Domain) → Aux.Range t) (P : OracleComp (Base + Aux) Out) (st : σ) :
    simulateQ (resolve answers) ((simulateQ (relay handler) P).run st) =
      (simulateQ handler (simulateQ (resolve answers) P)).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    cases t with
    | inl t =>
      have he : (relay (Aux := Aux) handler (.inl t)).run st = embed (Aux := Aux) ((handler t).run st) := rfl
      rw [he, resolve_embed]
      simp only [resolve, simulateQ_spec_query]
      exact bind_congr fun (z : Base.Range t × σ) => ih z.1 z.2
    | inr e =>
      rw [relay_aux]
      simp only [resolve, simulateQ_map, simulateQ_spec_query, map_pure, pure_bind]
      exact ih (answers e) st

/-- The state-free form of `relay`, used by a callback's oracle translation. -/
def relayPure (handler : QueryImpl Base (OracleComp Next)) :
    QueryImpl (Base + Aux) (OracleComp (Next + Aux))
  | .inl t => embed (handler t)
  | .inr e => (Next + Aux).query (.inr e)

/-- Resolving the auxiliary table commutes with the state-free translation. -/
theorem relayPure_fixed (handler : QueryImpl Base (OracleComp Next))
    (answers : (t : Aux.Domain) → Aux.Range t) (P : OracleComp (Base + Aux) Out) :
    simulateQ (resolve answers) (simulateQ (relayPure handler) P) =
      simulateQ handler (simulateQ (resolve answers) P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query] at ih ⊢
    cases t with
    | inl t =>
      simp only [relayPure, resolve_embed, resolve, simulateQ_spec_query]
      exact bind_congr ih
    | inr e =>
      simp only [relayPure, simulateQ_spec_query, resolve, pure_bind]
      exact ih (answers e)

section Concrete

variable {H Chal F Msg : Type} [DecidableEq H] [Inhabited Chal]
variable {m : Nat} {Stmt Proof Commit : Fin m → Type}

/-- The positional callback with one auxiliary port kept open. Its requests do
not spend a challenge position or advance the signing ordinal. -/
noncomputable def signedPosRun (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (WithSigner H Chal F Msg + Aux) Out) (q : Nat) (c : Fin (q + m) → Chal) :
    OracleComp (Table.ReplySpec F Msg + Aux) (RunOut m q (Out × Log F Msg)) := do
  let (o, s, j) ← (simulateQ (relay (Signing.signedPosImpl c)) P).run (((∅, []), 0), (0, []))
  embed (simulateQ (Signing.coinsOpen (F := F) (Msg := Msg)) (Signing.posTail (loggedSetting S) q c (o, j.2) s))

/-- Fixing the extra replies recovers exactly the standard positional callback. -/
theorem signedPosRun_fixed (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (WithSigner H Chal F Msg + Aux) Out) (q : Nat) (c : Fin (q + m) → Chal)
    (answers : (t : Aux.Domain) → Aux.Range t) :
    simulateQ (resolve answers) (signedPosRun S P q c) =
      Signing.signedPosRun S (simulateQ (resolve answers) P) q c := by
  unfold signedPosRun Signing.signedPosRun Signing.signedPosProgram
  simp only [simulateQ_bind, relay_fixed]
  apply bind_congr
  rintro ⟨o,s,j⟩
  exact resolve_embed (Base := Table.ReplySpec F Msg) answers _

/-- Run one complete callback against the frozen private tape and the
addressed signing log. Auxiliary requests bypass both caches unmodified. -/
def forwardTapePass [DecidableEq Msg] (P : OracleComp (Table.ReplySpec F Msg + Aux) Out)
    (memo : SigningTapeMemo F Msg) : OracleComp (SigningSpec F Msg + Aux) (Out × SigningTapeMemo F Msg) := do
  let oa := (fun z => (z.1, z.2.1)) <$> (simulateQ (relay Signing.fixedTapePassImpl) P).run (memo.1, fixedTape.begin)
  (fun z => (z.1.1, z.1.2, z.2)) <$> (simulateQ (relay Signing.Table.forward) oa).run memo.2

/-- Instantiating the auxiliary table commutes with both the tape cursor and
addressed signing cache, preserving all signing forwards. -/
theorem forwardTapePass_fixed [DecidableEq Msg] (P : OracleComp (Table.ReplySpec F Msg + Aux) Out)
    (memo : SigningTapeMemo F Msg) (answers : (t : Aux.Domain) → Aux.Range t) :
    simulateQ (resolve answers) (forwardTapePass P memo) =
      Signing.forwardTapePass (simulateQ (resolve answers) P) memo := by
  rw [forwardTapePass, Signing.forwardTapePass, simulateQ_map, relay_fixed, simulateQ_map, relay_fixed]
  rfl

/-- The actual positional callback forwards extra requests through both the
private coin tape and the addressed signing port. -/
noncomputable def signedStarPass [DecidableEq Msg] (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (WithSigner H Chal F Msg + Aux) Out) (q : Nat) (c : Fin (q + m) → Chal)
    (memo : SigningTapeMemo F Msg) : OracleComp (SigningSpec F Msg + Aux) (RunOut m q (Out × Log F Msg) × SigningTapeMemo F Msg) :=
  forwardTapePass (signedPosRun S P q c) memo

/-- The extra port specializes to the exact original fixed-tape signed pass. -/
theorem signedStarPass_fixed [DecidableEq Msg] (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (WithSigner H Chal F Msg + Aux) Out) (q : Nat) (c : Fin (q + m) → Chal)
    (memo : SigningTapeMemo F Msg) (answers : (t : Aux.Domain) → Aux.Range t) :
    simulateQ (resolve answers) (signedStarPass S P q c memo) =
      Signing.signedStarPass S (fun _ : Unit => simulateQ (resolve answers) P) q () c memo := by
  simp only [signedStarPass, Signing.signedStarPass, forwardTapePass_fixed, signedPosRun_fixed]

end Concrete


/-- Count a selected base port while giving every auxiliary query zero cost. -/
def baseCost (cost : U → Bool) : U ⊕ E → Bool
  | .inl t => cost t
  | .inr _ => false

private theorem embed_baseBudget (cost : U → Bool) (P : OracleComp Base Out) (q : Nat)
    (h : IsQueryBoundP P (fun t => cost t = true) q) :
    IsQueryBoundP (embed (Aux := Aux) P) (fun t => baseCost cost t = true) q := by
  refine h.simulateQ_of_step ?_ ?_
  · intro t ht
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro t ht
    exact (isQueryBoundP_query_iff _ _ 0).2 (fun hc => (ht hc).elim)

/-- Relaying an auxiliary oracle preserves the signing-call accounting of
the underlying stateful handler, even for adaptively chosen auxiliary inputs. -/
theorem relay_baseBudget (handler : QueryImpl Base (StateT σ (OracleComp Next)))
    (cost : U → Bool) (nextCost : V → Bool)
    (stepBound : ∀ t st, IsQueryBoundP ((handler t).run st) (fun u => nextCost u = true)
      (if cost t = true then 1 else 0))
    (P : OracleComp (Base + Aux) Out) (st : σ) (q : Nat)
    (h : IsQueryBoundP P (fun u => baseCost cost u = true) q) :
    IsQueryBoundP ((simulateQ (relay handler) P).run st) (fun u => baseCost nextCost u = true) q := by
  refine IsQueryBoundP.simulateQ_run_StateT_of_step h (fun t start => ?_) st
  cases t with
  | inl t => exact embed_baseBudget nextCost _ _ (stepBound t start)
  | inr e =>
    rw [relay_aux, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ 0).2 (fun hc => by cases hc)

/-- The coin tape and signing cache can only decrease the number of
external signer queries in one run, with any independent auxiliary interface. -/
theorem forwardTapePass_baseBudget {F Msg : Type} [DecidableEq Msg]
    (P : OracleComp (Table.ReplySpec F Msg + Aux) Out) (memo : SigningTapeMemo F Msg)
    (q : Nat) (h : IsQueryBoundP P (fun t => baseCost Sum.isRight t = true) q) :
    IsQueryBoundP (forwardTapePass P memo) (fun t => baseCost Sum.isRight t = true) q := by
  unfold forwardTapePass
  rw [isQueryBoundP_map_iff]
  apply relay_baseBudget _ Sum.isRight Sum.isRight forwardSigningStep_budget
  rw [isQueryBoundP_map_iff]
  exact relay_baseBudget _ Sum.isRight Sum.isRight fixedTapeStep_budget _ _ q h

/-- A query budget that counts only requested auxiliary addresses. -/
def auxCost (cost : E → Bool) : U ⊕ E → Bool
  | .inl _ => false
  | .inr t => cost t

private theorem embed_noAux (cost : E → Bool) (P : OracleComp Next Out) :
    IsQueryBoundP (embed (Aux := Aux) P) (fun t => auxCost cost t = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [embed]
  | query_bind t next ih =>
    simp only [embed, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    have he : IsQueryBoundP ((Next + Aux).query (.inl t) : OracleComp (Next + Aux) _)
        (fun t => auxCost cost t = true) 0 := (isQueryBoundP_query_iff _ _ 0).2 (by simp [auxCost])
    exact isQueryBoundP_bind he (fun answer _ => ih answer)

/-- The extra port forwards at most the ordinary budget of the selected
auxiliary request class. Base coin and signing responses cannot consume it. -/
theorem relay_auxBudget (handler : QueryImpl Base (StateT σ (OracleComp Next)))
    (P : OracleComp (Base + Aux) Out) (st : σ) (cost : E → Bool) (q : Nat)
    (h : IsQueryBoundP P (fun t => auxCost cost t = true) q) :
    IsQueryBoundP ((simulateQ (relay handler) P).run st) (fun t => auxCost cost t = true) q := by
  refine IsQueryBoundP.simulateQ_run_StateT_of_step h (fun t start => ?_) st
  cases t with
  | inl t => exact embed_noAux cost ((handler t).run start)
  | inr e =>
    rw [relay_aux, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro ht
    change 0 < (if cost e = true then 1 else 0)
    simpa only [auxCost] using (show 0 < (if cost e = true then 1 else 0) by simp [auxCost] at ht; simp [ht])

variable {H Chal F Msg : Type} [DecidableEq H] [Inhabited Chal] [DecidableEq Msg]
variable {m : Nat} {Stmt Proof Commit : Fin m → Type}

/-- In a complete live callback, neither the public verifier scan, tape
lookup, nor signing cache introduces an auxiliary call. -/
theorem signedStarPass_auxBudget (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (WithSigner H Chal F Msg + Aux) Out) (q : Nat) (c : Fin (q + m) → Chal)
    (memo : SigningTapeMemo F Msg) (cost : E → Bool) (s : Nat)
    (h : IsQueryBoundP P (fun t => auxCost cost t = true) s) :
    IsQueryBoundP (signedStarPass S P q c memo) (fun t => auxCost cost t = true) s := by
  unfold signedStarPass forwardTapePass
  rw [isQueryBoundP_map_iff]
  apply relay_auxBudget
  rw [isQueryBoundP_map_iff]
  apply relay_auxBudget
  unfold signedPosRun
  refine isQueryBoundP_bind (m := 0) (relay_auxBudget _ _ _ _ _ h) ?_
  rintro ⟨o,s,j⟩ _
  exact embed_noAux cost _


section Scheduler

variable {F Msg Point Key Answer Memo : Type}

private def schedulerCoin (n : Nat) : OracleComp (SigningSpec F Msg + Aux) (Fin (n + 1)) :=
  embed (Signing.signingScheduleCoin (F := F) (Msg := Msg) n)

private theorem lookup_fixed (answers : (t : Aux.Domain) → Aux.Range t)
    (P : OracleComp (unifSpec + rerunSpec Key Answer) Out) :
    simulateQ (resolve answers) (lookupCursor (schedulerCoin (F := F) (Msg := Msg) (Aux := Aux)) P) =
      lookupCursor (Signing.signingScheduleCoin (F := F) (Msg := Msg)) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    rcases t with n | key
    · rw [lookupCursor_coin, lookupCursor_coin, simulateQ_bind, schedulerCoin]
      have hc := resolve_embed (Base := SigningSpec F Msg) answers (Signing.signingScheduleCoin n)
      rw [hc]
      exact bind_congr ih
    · rw [lookupCursor_pass, lookupCursor_pass, simulateQ_pure]

private def cursorOriginal
    (init : Point → OracleComp (SigningSpec F Msg + Aux) Memo)
    (centre : OracleComp (SigningSpec F Msg + Aux) Key)
    (pass : Point → Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (target : Key → Answer → Option (LateTarget Point Msg))
    (rest : Key → Answer → OracleComp (unifSpec + rerunSpec Key Answer) Out) (Q : Point) :
    OracleComp (SigningSpec F Msg + Aux) (Option (LateTarget Point Msg) × SigningCursorState Key Answer Out Memo) := do
  let memo ← init Q
  let key ← centre
  let (answer, memo) ← pass Q key memo
  let cursor ← lookupCursor schedulerCoin (rest key answer)
  pure (target key answer, (memo, cursor))

private theorem cursorOriginal_fixed (answers : (t : Aux.Domain) → Aux.Range t)
    (init : Point → OracleComp (SigningSpec F Msg + Aux) Memo)
    (centre : OracleComp (SigningSpec F Msg + Aux) Key)
    (pass : Point → Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (target : Key → Answer → Option (LateTarget Point Msg))
    (rest : Key → Answer → OracleComp (unifSpec + rerunSpec Key Answer) Out) (Q : Point) :
    simulateQ (resolve answers) (cursorOriginal init centre pass target rest Q) =
      signingCursorOriginal (fun Q => simulateQ (resolve answers) (init Q)) (simulateQ (resolve answers) centre)
        (fun Q key memo => simulateQ (resolve answers) (pass Q key memo)) target rest Q := by
  simp only [cursorOriginal, signingCursorOriginal, simulateQ_bind, simulateQ_pure, lookup_fixed]

private def cursorNext
    (pass : Point → Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (recover : Out → Option (Signature F)) (Q : Point) (st : SigningCursorState Key Answer Out Memo) :
    OracleComp (SigningSpec F Msg + Aux) (Option (SigningCursorState Key Answer Out Memo ⊕ Signature F)) :=
  match st.2 with
  | .done _ => pure none
  | .pending key resume => do
      let (answer, memo) ← pass Q key st.1
      let cursor ← lookupCursor schedulerCoin (resume answer)
      match cursor with
      | .done out => pure ((recover out).map Sum.inr)
      | .pending next resume => pure (some (.inl (memo, .pending next resume)))

private theorem cursorNext_fixed (answers : (t : Aux.Domain) → Aux.Range t)
    (pass : Point → Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (recover : Out → Option (Signature F)) (Q : Point) (st : SigningCursorState Key Answer Out Memo) :
    simulateQ (resolve answers) (cursorNext pass recover Q st) =
      signingCursorNext (fun Q key memo => simulateQ (resolve answers) (pass Q key memo)) recover Q st := by
  cases st with
  | mk memo cursor =>
    cases cursor with
    | done _ => simp [cursorNext, signingCursorNext]
    | pending key resume =>
      simp only [cursorNext, signingCursorNext, simulateQ_bind, lookup_fixed]
      refine bind_congr fun z => bind_congr fun k => ?_
      cases k <;> simp

private def capped {State : Type}
    (next : State → OracleComp (SigningSpec F Msg + Aux) (Option (State ⊕ Signature F))) :
    Nat → State → OracleComp (SigningSpec F Msg + Aux) (Option (Signature F))
  | 0, _ => pure none
  | T + 1, st => do
      let r ← next st
      match r with
      | none => pure none
      | some (.inl updated) => capped next T updated
      | some (.inr signature) => pure (some signature)

private theorem capped_fixed {State : Type} (answers : (t : Aux.Domain) → Aux.Range t)
    (next : State → OracleComp (SigningSpec F Msg + Aux) (Option (State ⊕ Signature F)))
    (T : Nat) (st : State) :
    simulateQ (resolve answers) (capped next T st) =
      cappedLateReplays (fun st => simulateQ (resolve answers) (next st)) T st := by
  induction T generalizing st with
  | zero => rfl
  | succ T ih =>
    simp only [capped, cappedLateReplays, simulateQ_bind]
    refine bind_congr fun z => ?_
    rcases z with _ | (updated | signature) <;> simp [ih]

/-- The extra port of a positional client remains live in both phases. -/
structure Client (F Point Msg : Type) {E : Type} (Aux : OracleSpec E) where
  State : Type
  original : Point → OracleComp (SigningSpec F Msg + Aux) (Option (LateTarget Point Msg) × State)
  replays : Point → State → OracleComp (SigningSpec F Msg + Aux) (Option (Signature F))

/-- Forward auxiliary queries in every complete pass of the actual bounded
first-accepting schedule. The original and replay phases remain separately
observable to the handlers on the outside. -/
noncomputable def client {H Chal : Type} [DecidableEq H] [Inhabited Chal] [DecidableEq Msg]
    {m : Nat} {Stmt Proof Commit : Fin m → Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)
    (P : Point → OracleComp (WithSigner H Chal F Msg + Aux) Out) (q T : Nat)
    (target : (Fin (q + m) → Chal) → RunOut m q (Out × Log F Msg) → Option (LateTarget Point Msg))
    (recover : Option ((Out × Log F Msg) × ((i : Fin m) → Proof i)) → Option (Signature F)) :
    Client F Point Msg Aux where
  State := SigningCursorState (Fin (q + m) → Chal) (RunOut m q (Out × Log F Msg))
    (Option ((Out × Log F Msg) × ((i : Fin m) → Proof i))) (SigningTapeMemo F Msg)
  original := cursorOriginal (fun Q => embed (Signing.initSigningTape Q))
    (embed (liftComp ($ᵗ (Fin (q + m) → Chal)) (SigningSpec F Msg)))
    (fun Q c memo => signedStarPass S (P Q) q c memo) target (firstAcceptingAfterBase (loggedSetting S) κ q)
  replays Q st :=
    match signingCursorFinished recover st with
    | some result => pure result
    | none => capped (cursorNext (fun Q c memo => signedStarPass S (P Q) q c memo) recover Q) T st

/-- Both phases of the auxiliary client specialize to the exact original
bounded-replay client at any fixed auxiliary response table. -/
theorem client_fixed {H Chal : Type} [DecidableEq H] [Inhabited Chal] [DecidableEq Msg]
    {m : Nat} {Stmt Proof Commit : Fin m → Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)
    (P : Point → OracleComp (WithSigner H Chal F Msg + Aux) Out) (q T : Nat)
    (target : (Fin (q + m) → Chal) → RunOut m q (Out × Log F Msg) → Option (LateTarget Point Msg))
    (recover : Option ((Out × Log F Msg) × ((i : Fin m) → Proof i)) → Option (Signature F))
    (answers : (t : Aux.Domain) → Aux.Range t) :
    let c := client S κ P q T target recover
    let old := firstAcceptingLiveSigningClient S (fun Q => simulateQ (resolve answers) (P Q)) κ q T target recover
    (∀ Q, simulateQ (resolve answers) (c.original Q) = old.original Q) ∧
      (∀ Q st, simulateQ (resolve answers) (c.replays Q st) = old.replays Q st) := by
  dsimp only [client, firstAcceptingLiveSigningClient, firstAcceptingSigningClient]
  constructor
  · intro Q
    simp only [cursorOriginal_fixed]
    have hInit (Q' : Point) := resolve_embed (Base := SigningSpec F Msg) answers (Signing.initSigningTape Q')
    have hCentre := resolve_embed (Base := SigningSpec F Msg) answers (liftComp ($ᵗ (Fin (q + m) → Chal)) (SigningSpec F Msg))
    simp only [hInit, hCentre, signedStarPass_fixed]
    rfl
  · intro Q st
    cases h : signingCursorFinished recover st with
    | some z => simp
    | none =>
      simp only [capped_fixed, cursorNext_fixed, signedStarPass_fixed]
      rfl

end Scheduler


section SchedulerBudget

variable {F Msg Point Key Answer Memo : Type}

private theorem lookup_auxBudget (P : OracleComp (unifSpec + rerunSpec Key Answer) Out) (cost : E → Bool) :
    IsQueryBoundP (lookupCursor (schedulerCoin (F := F) (Msg := Msg) (Aux := Aux)) P)
      (fun t => auxCost cost t = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t next ih =>
    rcases t with n | key
    · rw [lookupCursor_coin]
      exact isQueryBoundP_bind (m := 0) (embed_noAux cost _) (fun a _ => ih a)
    · rw [lookupCursor_pass]
      simp

private theorem cursorNext_auxBudget (cost : E → Bool)
    (pass : Point → Key → Memo → OracleComp (SigningSpec F Msg + Aux) (Answer × Memo))
    (recover : Out → Option (Signature F)) (Q : Point) (st : SigningCursorState Key Answer Out Memo) (s : Nat)
    (hpass : ∀ key memo, IsQueryBoundP (pass Q key memo) (fun t => auxCost cost t = true) s) :
    IsQueryBoundP (cursorNext pass recover Q st) (fun t => auxCost cost t = true) s := by
  obtain ⟨memo, cursor⟩ := st
  cases cursor with
  | done _ => simp [cursorNext]
  | pending key resume =>
    unfold cursorNext
    refine isQueryBoundP_bind (m := 0) (hpass key memo) (fun r _ => ?_)
    refine isQueryBoundP_bind (m := 0) (lookup_auxBudget (resume r.1) cost) (fun c _ => ?_)
    cases c <;> simp

private theorem capped_auxBudget {State : Type} (cost : E → Bool)
    (next : State → OracleComp (SigningSpec F Msg + Aux) (Option (State ⊕ Signature F)))
    (T s : Nat) (st : State) (hnext : ∀ st, IsQueryBoundP (next st) (fun t => auxCost cost t = true) s) :
    IsQueryBoundP (capped next T st) (fun t => auxCost cost t = true) (T * s) := by
  induction T generalizing st with
  | zero => simp [capped]
  | succ T ih =>
    rw [capped, Nat.succ_mul, Nat.add_comm (T * s) s]
    refine isQueryBoundP_bind (hnext st) (fun r _ => ?_)
    rcases r with _ | (updated | signature)
    · exact isQueryBoundP_pure _ _ _
    · exact ih updated
    · exact isQueryBoundP_pure _ _ _

/-- The extra port has one base-pass budget and at most `T` complete replay
budgets in the same scheduler used for physical signing. -/
theorem client_auxBudget {H Chal : Type} [DecidableEq H] [Inhabited Chal] [DecidableEq Msg]
    {m : Nat} {Stmt Proof Commit : Fin m → Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → Socket.PairSlot Chal)
    (P : Point → OracleComp (WithSigner H Chal F Msg + Aux) Out) (q T : Nat)
    (target : (Fin (q + m) → Chal) → RunOut m q (Out × Log F Msg) → Option (LateTarget Point Msg))
    (recover : Option ((Out × Log F Msg) × ((i : Fin m) → Proof i)) → Option (Signature F))
    (cost : E → Bool) (s : Nat) (Q : Point) (hP : IsQueryBoundP (P Q) (fun t => auxCost cost t = true) s) :
    let c := client S κ P q T target recover
    IsQueryBoundP (c.original Q) (fun t => auxCost cost t = true) s ∧
      (∀ st, IsQueryBoundP (c.replays Q st) (fun t => auxCost cost t = true) (T * s)) := by
  dsimp only [client]
  constructor
  · unfold cursorOriginal
    rw [show s = 0 + (0 + (s + (0 + 0))) by simp]
    refine isQueryBoundP_bind (embed_noAux cost _) (fun memo _ => ?_)
    refine isQueryBoundP_bind (embed_noAux cost _) (fun centre _ => ?_)
    refine isQueryBoundP_bind (signedStarPass_auxBudget S (P Q) q centre memo cost s hP) (fun result _ => ?_)
    refine isQueryBoundP_bind (lookup_auxBudget _ cost) (fun _ _ => ?_)
    exact isQueryBoundP_pure _ _ 0
  · intro st
    cases h : signingCursorFinished recover st with
    | some _ => exact isQueryBoundP_pure _ _ _
    | none =>
      exact capped_auxBudget cost _ T s st (fun state =>
        cursorNext_auxBudget cost _ recover Q state s (fun c memo => signedStarPass_auxBudget S (P Q) q c memo cost s hP))

end SchedulerBudget

end DeviceBinding.Signing.ReplayAuxiliary

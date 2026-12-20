-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningPhysical
import DeviceBinding.SigningOriginalLog
import DeviceBinding.SigningStarLiveCount
import DeviceBinding.SigningTape

/-! # Live signing callbacks for fixed-tape Star extraction -/

namespace DeviceBinding.Signing

open OracleComp OracleSpec Rewinding Star Socket

variable {F Msg Point Q A B : Type} [DecidableEq Msg]

/-- The private coin world and addressed signing cache shared by the complete passes. -/
abbrev SigningTapeMemo (F Msg : Type) := fixedTape.World × SigningCache F Msg

/-- Every attempt starts with an empty private tape and signing cache. -/
def initSigningTape (_ : Point) : OracleComp (SigningSpec F Msg) (SigningTapeMemo F Msg) :=
  pure (fixedTape.empty, fun _ => none)

/-- Forward a complete pass to the one external signer through its addressed cache. -/
def forwardTapePass (oa : OracleComp (Table.ReplySpec F Msg) A) (memo : SigningTapeMemo F Msg) :
    OracleComp (SigningSpec F Msg) (A × SigningTapeMemo F Msg) :=
  (fun z => (z.1.1, z.1.2, z.2)) <$>
    (simulateQ Table.forward ((fixedTapePass oa).run memo.1)).run memo.2

/-- A cache miss costs one live signing call and a hit costs none. -/
theorem forwardSigningStep_budget (t : (Table.ReplySpec F Msg).Domain) (cache : SigningCache F Msg) :
    IsQueryBoundP ((Table.forward (F := F) (Msg := Msg) t).run cache) (fun u => u.isRight = true)
      (if t.isRight = true then 1 else 0) := by
  cases t with
  | inl n =>
    change IsQueryBoundP ((StateT.lift ((SigningSpec F Msg).query (.inl n)) :
      StateT (SigningCache F Msg) (OracleComp (SigningSpec F Msg)) _).run cache) _ 0
    rw [StateT.run_lift, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun a _ => isQueryBoundP_pure _ _ _)
  | inr key =>
    change IsQueryBoundP (match cache key with
      | some v => pure (v, cache)
      | none => (fun v => (v, Function.update cache key (some v))) <$>
        ((SigningSpec F Msg).query (.inr key.2) : OracleComp (SigningSpec F Msg) _)) _ 1
    split
    · simp
    · rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

/-- A tape pass forwards at most the ordinary per-pass budget of signing queries. -/
theorem forwardTapePass_budget (oa : OracleComp (Table.ReplySpec F Msg) A) (memo : SigningTapeMemo F Msg)
    (per : ℕ) (hBound : IsQueryBoundP oa (fun t => t.isRight = true) per) :
    IsQueryBoundP (forwardTapePass oa memo) (fun t => t.isRight = true) per := by
  rw [forwardTapePass, isQueryBoundP_map_iff]
  apply IsQueryBoundP.simulateQ_run_StateT_of_step (fixedTapePass_budget oa memo.1 per hBound)
  exact forwardSigningStep_budget

section Laws

variable [Field F] [AddCommGroup Point] [Module F Point] [Fintype F]
variable (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)

private theorem tableLive_bind (oa : OracleComp (Table.ReplySpec F Msg) A)
    (next : A → OracleComp (Table.ReplySpec F Msg) B) (cache : SigningCache F Msg) (log : Log F Msg) :
    Table.live xModOrder G hash d (oa >>= next) cache log =
      Table.live xModOrder G hash d oa cache log >>= fun z =>
        Table.live xModOrder G hash d (next z.1.1) z.1.2 z.2 := by
  simp only [Table.live, simulateQ_bind, StateT.run_bind]

private theorem tableLive_map (oa : OracleComp (Table.ReplySpec F Msg) A)
    (f : A → B) (cache : SigningCache F Msg) (log : Log F Msg) :
    Table.live xModOrder G hash d (f <$> oa) cache log =
      (fun z => ((f z.1.1, z.1.2), z.2)) <$> Table.live xModOrder G hash d oa cache log := by
  simp only [Table.live, simulateQ_map, StateT.run_map]

private theorem tableLive_coin (n : ℕ) (cache : SigningCache F Msg) (log : Log F Msg) :
    Table.live xModOrder G hash d ((Table.ReplySpec F Msg).query (.inl n)) cache log =
      (fun coin => ((coin, cache), log)) <$> schedulerCoin n := by
  simp only [Table.live, simulateQ_spec_query, Table.forward, StateT.run_lift, bind_pure_comp,
    simulateQ_map, StateT.run_map, signingCoins_run, Functor.map_map]
  rfl

private theorem mapBind_congr {X Y Z R : Type} (oa : ProbComp X) (leftMap : X → Y) (rightMap : X → Z)
    {left : Y → ProbComp R} {right : Z → ProbComp R}
    (h : ∀ a, left (leftMap a) = right (rightMap a)) :
    ((leftMap <$> oa) >>= left) = ((rightMap <$> oa) >>= right) :=
  (bind_map_left _ _ _).trans ((bind_congr h).trans (bind_map_left _ _ _).symm)

private theorem livePass_forwardTape (openPass : Q → OracleComp (Table.ReplySpec F Msg) A)
    (key : Q) (w : fixedTape.World) (cache : SigningCache F Msg) (log : Log F Msg) :
    (livePass xModOrder G hash d (fun _ key => forwardTapePass (openPass key)) key).run ((w, cache), log) =
      (fun z => (z.1.1.1, (z.1.1.2, z.1.2), z.2)) <$>
        Table.live xModOrder G hash d ((fixedTapePass (openPass key)).run w) cache log := by
  change (fun z => (z.1.1, z.1.2, z.2)) <$>
      (simulateQ (signingImpl xModOrder G hash d) (forwardTapePass (openPass key) (w, cache))).run log = _
  simp only [forwardTapePass, Table.live, simulateQ_map, StateT.run_map, Functor.map_map]

/-- Forgetting the new private tape after the first callback preserves the complete
ordinary pass, including the updated reply cache and the external signer's log. -/
theorem livePass_forwardTape_empty (openPass : Q → OracleComp (Table.ReplySpec F Msg) A)
    (key : Q) (cache : SigningCache F Msg) (log : Log F Msg) :
    (fun z => ((z.1, z.2.1.2), z.2.2)) <$>
        (livePass xModOrder G hash d (fun _ key => forwardTapePass (openPass key)) key).run
          ((fixedTape.empty, cache), log) =
      Table.live xModOrder G hash d (openPass key) cache log := by
  have h := tableLive_map xModOrder G hash d ((fixedTapePass (openPass key)).run fixedTape.empty)
    Prod.fst cache log
  rw [← StateT.run'_eq, fixedTapePass_empty] at h
  rw [livePass_forwardTape, h]
  simp only [Functor.map_map]

/-- The counted live interpreter is the addressed-reply schedule through one signer.
The equality preserves the extractor output, actual count, private world, reply cache,
and full signer log. -/
theorem liveFixedTapeSchedule_state (openPass : Q → OracleComp (Table.ReplySpec F Msg) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) (w : fixedTape.World)
    (count : ℕ) (cache : SigningCache F Msg) (log : Log F Msg) :
    ((simulateQ (countLookupCallbacks livePassCoin
      (livePass xModOrder G hash d (fun _ key => forwardTapePass (openPass key)))) alg).run count).run
      ((w, cache), log) =
      (fun z => ((z.1.1.1, z.1.1.2.2), ((z.1.1.2.1, z.1.2), z.2))) <$>
        Table.live xModOrder G hash d ((simulateQ (countedFixedTapePass openPass) alg).run (w, count)) cache log := by
  induction alg using OracleComp.inductionOn generalizing w count cache log with
  | pure b => simp [Table.live]
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, tableLive_bind, map_bind]
    cases t with
    | inl n =>
      change (((fun a => (a, count)) <$> livePassCoin (F := F) (Msg := Msg) (Memo := SigningTapeMemo F Msg) n).run
          ((w, cache), log) >>= _) =
        (Table.live xModOrder G hash d ((StateT.lift ((Table.ReplySpec F Msg).query (.inl n)) :
          StateT (fixedTape.World × ℕ) (OracleComp (Table.ReplySpec F Msg)) _).run (w, count)) cache log >>= _)
      rw [StateT.run_map, StateT.run_lift]
      simp only [bind_pure_comp, tableLive_map, tableLive_coin]
      change ((fun z => ((z.1, count), z.2)) <$> ((fun a => (a, (w, cache), log)) <$> schedulerCoin n)) >>= _ = _
      simp only [Functor.map_map]
      refine mapBind_congr (schedulerCoin n) _ _ ?_
      exact fun a => ih a w count cache log
    | inr key =>
      change (((fun a => (a, count + 1)) <$>
          livePass xModOrder G hash d (fun _ key => forwardTapePass (openPass key)) key).run
            ((w, cache), log) >>= _) =
        (Table.live xModOrder G hash d ((fun z => (z.1, z.2, count + 1)) <$>
          (fixedTapePass (openPass key)).run w) cache log >>= _)
      rw [StateT.run_map, livePass_forwardTape, tableLive_map]
      simp only [Functor.map_map]
      refine mapBind_congr (Table.live xModOrder G hash d ((fixedTapePass (openPass key)).run w) cache log) _ _ ?_
      exact fun z => ih z.1.1.1 z.1.1.2 (count + 1) z.1.2 z.2

/-- Starting from an empty memo, the output, count, and signer log have the joint
law of `Table.live` applied to the open fixed-tape schedule. -/
theorem liveFixedTapeSchedule_eq (openPass : Q → OracleComp (Table.ReplySpec F Msg) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) (log : Log F Msg) :
    (fun z => (z.1, z.2.2)) <$> ((simulateQ (countLookupCallbacks livePassCoin
      (livePass xModOrder G hash d (fun _ key => forwardTapePass (openPass key)))) alg).run 0).run
      ((fixedTape.empty, fun _ => none), log) =
      (fun z => (z.1.1, z.2)) <$> Table.live xModOrder G hash d (fixedTapeSchedule openPass alg) (fun _ => none) log := by
  rw [liveFixedTapeSchedule_state, fixedTapeSchedule, tableLive_map]
  simp only [Functor.map_map]

end Laws

section Concrete

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [Inhabited Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out)
variable (prover : Point → OracleComp (WithSigner H Chal F Msg) Out)

/-- The concrete callback reruns the original positional prover and verifier with the
shared tape and one addressed signing cache. -/
noncomputable def signedStarPass (q : ℕ) (key : Point) (centre : Fin (q + m) → Chal)
    (memo : SigningTapeMemo F Msg) :
    OracleComp (SigningSpec F Msg) (RunOut m q (Out × Log F Msg) × SigningTapeMemo F Msg) :=
  forwardTapePass (signedPosRun S (prover key) q centre) memo

/-- The concrete callback forwards at most the prover's own per-pass signing budget. -/
theorem signedStarPass_budget (q : ℕ) (key : Point) (per : ℕ)
    (hBound : IsQueryBoundP (prover key) (fun t => t.isRight = true) per)
    (centre : Fin (q + m) → Chal) (memo : SigningTapeMemo F Msg) :
    IsQueryBoundP (signedStarPass S prover q key centre memo) (fun t => t.isRight = true) per :=
  forwardTapePass_budget _ memo per (signedPosRun_budget S (prover key) q centre per hBound)

variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] (κ : Fin m → PairSlot Chal)

/-- Run the original and capped Star passes against one signing challenger. -/
noncomputable def firstAcceptingLiveSigningClient (q horizon : ℕ)
    (target : (Fin (q + m) → Chal) → RunOut m q (Out × Log F Msg) → Option (LateTarget Point Msg))
    (recover : Option ((Out × Log F Msg) × ((i : Fin m) → Proof i)) → Option (Signature F)) :
    LateReplayClient F Point Msg :=
  firstAcceptingSigningClient (loggedSetting S) κ q horizon initSigningTape (signedStarPass S prover q) target recover

variable [Field F] [AddCommGroup Point] [Module F Point]
variable (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)

omit [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] in
/-- At the end of the first real callback, the base run's chronological signing log
is exactly the log held by the external signing challenger. -/
theorem signedStarOriginal_log [Fintype F] (q : ℕ) (centre : Fin (q + m) → Chal)
    (z : RunOut m q (Out × Log F Msg) × (SigningTapeMemo F Msg × Log F Msg))
    (hz : z ∈ support ((livePass xModOrder G hash d (signedStarPass S prover q) centre).run
      ((fixedTape.empty, fun _ => none), []))) : z.1.out.2 = z.2.2 := by
  have h := livePass_forwardTape_empty xModOrder G hash d (signedPosRun S (prover (d • G)) q) centre
    (fun _ => none) []
  have hz' : ((z.1, z.2.1.2), z.2.2) ∈ support
      (Table.live xModOrder G hash d (signedPosRun S (prover (d • G)) q centre) (fun _ => none) []) := by
    rw [← h, support_map]
    exact ⟨z, hz, rfl⟩
  exact signedPosRun_originalLog_eq xModOrder G hash d S (prover (d • G)) q centre _ hz'

/-- The actual counted interpreter and the physical signing extractor have exactly the
same joint output, count, and external signing log. -/
theorem directFirstAcceptingSignedOutput_eq [Fintype F] (q : ℕ) :
    (fun z => (z.1, z.2.2)) <$> ((simulateQ (countLookupCallbacks livePassCoin
      (livePass xModOrder G hash d (signedStarPass S prover q)))
      (FirstAccepting.alg (loggedSetting S) κ q)).run 0).run ((fixedTape.empty, fun _ => none), []) =
      (fun z => (z.1.1, z.2)) <$> Table.live xModOrder G hash d
        (signingExtract S κ (prover (d • G)) q) (fun _ => none) [] :=
  liveFixedTapeSchedule_eq xModOrder G hash d (signedPosRun S (prover (d • G)) q)
    (FirstAccepting.alg (loggedSetting S) κ q) []

/-- The real signer's count is the count of the complete addressed fixed-tape schedule. -/
theorem directFirstAcceptingSignedCount_eq [Fintype F] (q : ℕ) :
    directFirstAcceptingSignedCount xModOrder G hash d (loggedSetting S) κ q initSigningTape (signedStarPass S prover q) =
      (fun z => z.1.1.2) <$> Table.live xModOrder G hash d
        (signingExtract S κ (prover (d • G)) q) (fun _ => none) [] := by
  rw [directFirstAcceptingSignedCount, initSigningTape, simulateQ_pure, StateT.run_pure, pure_bind]
  simpa only [Functor.map_map] using congrArg (fun p => (fun z => z.1.2) <$> p)
    (directFirstAcceptingSignedOutput_eq S prover κ xModOrder G hash d q)

end Concrete
end DeviceBinding.Signing

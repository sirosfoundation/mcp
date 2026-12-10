-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchCoupling

/-! The miss observable for an actual memoized original followed by the
all-trials physical continuation, at a uniform completion of the earlier
canonical SHAKE cells. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork Signing.ReplayAuxiliary
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {honest : Nat} {A B Z Q : Type}

private abbrev Sched (Q Z : Type) := unifSpec + rerunSpec Q Z

private def drive (passes : Q → OracleComp (IndexedReplies honest) Z)
    (alg : OracleComp (Sched Q Z) B) (memo : IndexedMemo honest) (count : Nat) :
    OracleComp (IndexedPhysical honest) B :=
  (fun z => z.1.1) <$> (simulateQ Signing.Table.forward
    ((simulateQ (Signing.countedFixedTapePass passes) alg).run (memo.1, count))).run memo.2

private theorem drive_map (passes : Q → OracleComp (IndexedReplies honest) Z)
    (alg : OracleComp (Sched Q Z) A) (f : A → B) (memo : IndexedMemo honest) (count : Nat) :
    drive passes (f <$> alg) memo count = f <$> drive passes alg memo count := by
  simp only [drive, simulateQ_map, StateT.run_map, Functor.map_map]

private theorem drive_pass (passes : Q → OracleComp (IndexedReplies honest) Z) (i : Q)
    (next : Z → OracleComp (Sched Q Z) B) (memo : IndexedMemo honest) (count : Nat) :
    drive passes ((Sched Q Z).query (.inr i) >>= next) memo count =
      (Signing.forwardTapePass (passes i) memo >>= fun z => drive passes (next z.1) z.2 (count+1)) := by
  have step : (Signing.countedFixedTapePass passes (.inr i)).run (memo.1,count) =
    (fun z => (z.1,z.2,count+1)) <$> (Signing.fixedTapePass (passes i)).run memo.1 := rfl
  simp only [drive, Signing.forwardTapePass, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    step, bind_map_left, map_bind]

private theorem drive_coins (passes : Q → OracleComp (IndexedReplies honest) Z) (draw : ProbComp A)
    (next : A → OracleComp (Sched Q Z) B) (memo : IndexedMemo honest) (count : Nat) :
    drive passes (liftComp draw (Sched Q Z) >>= next) memo count =
      (liftComp draw (IndexedPhysical honest) >>= fun a => drive passes (next a) memo count) := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n cont ih =>
    simp only [liftComp_bind, liftComp_liftM_query, bind_assoc]
    have coin : ∀ tail : Fin (n+1) → OracleComp (Sched Q Z) B,
        drive passes ((Sched Q Z).query (.inl n) >>= tail) memo count =
        (((IndexedPhysical honest).query (.inl n) : OracleComp (IndexedPhysical honest) _) >>= fun v => drive passes (tail v) memo count) := by
      intro tail
      have step : (Signing.countedFixedTapePass passes (.inl n)).run (memo.1,count) =
        (fun v => (v,memo.1,count)) <$> ((IndexedReplies honest).query (.inl n) : OracleComp (IndexedReplies honest) _) := by
        simp [Signing.countedFixedTapePass, StateT.run_lift]
      have forward : (Signing.Table.forward (F := P256Scalar) (Msg := SignRequest honest) (.inl n)).run memo.2 =
        (fun v => (v,memo.2)) <$> ((IndexedPhysical honest).query (.inl n) : OracleComp (IndexedPhysical honest) _) := by
        simp [Signing.Table.forward, StateT.run_lift]
      simp only [drive, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, step, forward, bind_map_left, map_bind]
    change drive passes ((Sched Q Z).query (.inl n) >>= fun v => liftComp (cont v) (Sched Q Z) >>= next) memo count = _
    rw [coin]
    exact bind_congr ih

private theorem signer_coins (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (draw : ProbComp A) (logs : Logs honest) :
    (simulateQ (fixedSigner keys sha) (liftComp draw (IndexedPhysical honest))).run logs =
      (fun a => (a,logs)) <$> draw := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n cont ih =>
    simp only [liftComp_bind, liftComp_liftM_query, simulateQ_bind, StateT.run_bind, map_bind]
    change (StateT.lift (liftM (unifSpec.query n)) : StateT (Logs honest) ProbComp _).run logs >>= _ = _
    rw [StateT.run_lift, bind_assoc]
    exact bind_congr fun v => ih v

private theorem run_drive (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (prior : BindingDigest → Option Prefix128)
    (accepted : A × Signing.Log P256Scalar (SignRequest honest) → Bool)
    (root : A × Signing.Log P256Scalar (SignRequest honest) → BindingDigest) (T : Nat) (logs : Logs honest) :
    let passes := fun c => openPass (answersAt sha (joinedShake outside c)) P
    Prod.fst <$> run keys sha outside P prior accepted root T logs = (do
      let c ← drawWords
      let xs ← $ᵗ (Fin T → Prefix128)
      (simulateQ (fixedSigner keys sha) (drive passes
        (trialRows prior (fun z => accepted z && (prior (root z)).isNone) root c xs)
        (fixedTape.empty, fun _ => none) 0)).run' logs) := by
  intro passes
  simp only [run, runWallet_fixed, resolve_embed, Functor.map_map, Signing.fixedTapeSchedule,
    simulateQ_map, StateT.run_map]
  change ((fun z => z.1.1.1) <$> (simulateQ (fixedSigner keys sha)
    ((simulateQ Signing.Table.forward
      ((simulateQ (Signing.countedFixedTapePass passes) (algorithm prior accepted root T)).run (fixedTape.empty,0))).run
        (fun _ => none))).run logs) = _
  have proj : (fun z => z.1.1.1) <$> (simulateQ (fixedSigner keys sha)
    ((simulateQ Signing.Table.forward
      ((simulateQ (Signing.countedFixedTapePass passes) (algorithm prior accepted root T)).run (fixedTape.empty,0))).run
        (fun _ => none))).run logs =
    (simulateQ (fixedSigner keys sha) (drive passes (algorithm prior accepted root T)
      (fixedTape.empty,fun _ => none) 0)).run' logs := by
    simp only [drive, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [proj]
  simp only [algorithm, drive_coins, simulateQ_bind, StateT.run'_bind', signer_coins, bind_map_left]

/-- The signer and both public ports stay open. Only an eligible original
initiates the T physical retries, always at its observed root and word. -/
def originalAndTrials (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (prior : BindingDigest → Option Prefix128)
    {T : Nat} (xs : Fin T → Prefix128) : OracleComp (WalletClient honest) (A × Option (Prefix128 × A)) := do
  let ((a,_),memo) ← indexedTapePass P (fixedTape.empty,fun _ => none)
  if accepted a && (prior (root a)).isNone then
    let originalWord ← (WalletClient honest).query (.inr (.inr (ShakeProjection.address (root a))))
    Prod.mk a <$> completeTrials P accepted root (root a) originalWord xs memo
  else pure (a,none)

def missed {C D : Type} (good : C → Bool) (z : C × Option D) : Bool := good z.1 && z.2.isNone

private theorem fixed_bad (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (prior : BindingDigest → Option Prefix128) (accepted : A → Bool) (root : A → BindingDigest)
    (c : DigestWords) {T : Nat} (xs : Fin T → Prefix128) (logs : Logs honest) :
    let base := joinedShake outside (filled prior c)
    let good := fun a => accepted a && (prior (root a)).isNone
    let passes := fun table => openPass (answersAt sha (joinedShake outside table)) P
    (fun z => missed good z.1) <$> fixedPublic sha base (runWallet keys (originalAndTrials P accepted root prior xs) logs) =ᵈ
      missed (fun z => good z.1) <$> (simulateQ (fixedSigner keys sha) (drive passes
        (trialRows prior (fun z => good z.1) (fun z => root z.1) c xs) (fixedTape.empty,fun _ => none) 0)).run' logs := by
  intro base good passes
  rw [runWallet_fixed]
  simp only [originalAndTrials, simulateQ_bind, indexedTapePass_fixed, StateT.run_bind, map_bind,
    trialRows, drive_pass, StateT.run'_bind']
  apply OracleComp.EvalDistEq.bind_congr_of_support
  rintro ⟨⟨⟨a,log⟩,memo⟩,after⟩ _
  let k := root a
  let inputs := fun i => filled prior (Function.update c k (xs i))
  let select := fun r => checkTrials (fun z => good z.1) (fun z => root z.1) c (a,log) xs r
  change _ =ᵈ missed (fun z => good z.1) <$> (simulateQ (fixedSigner keys sha)
    (drive passes (EagerRestrict.readFin T inputs >>= fun r => pure (select r)) memo 1)).run' after
  rw [bind_pure_comp, drive_map, simulateQ_map, StateT.run'_eq, StateT.run_map]
  simp only [Functor.map_map]
  by_cases eligible : good a = true
  · have fresh : prior k = none := by simpa [k] using (Bool.and_eq_true_iff.mp eligible).2
    have lookup : base (ShakeProjection.address k) = c k := by simp [base, joinedShake, filled, fresh]
    simp only [show (accepted a && (prior (root a)).isNone) = true from eligible, ↓reduceIte,
      simulateQ_bind, simulateQ_spec_query, resolve, answersAt, pure_bind, simulateQ_map, StateT.run_map,
      Functor.map_map]
    have eq := completeTrials_counted sha outside P accepted root prior c (a,log) fresh T xs memo 1
    dsimp only at eq
    rw [show base (ShakeProjection.address (root a)) = c (root a) from lookup]
    rw [eq]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, drive,
      missed, select, checkTrials, eligible, Bool.true_and, Option.isNone_map]
    rfl
  · have failed : good a = false := Bool.eq_false_iff.mpr eligible
    simp only [show (accepted a && (prior (root a)).isNone) = false from failed, Bool.false_eq_true, ↓reduceIte,
      simulateQ_pure, StateT.run_pure, map_pure, missed, failed, Bool.false_and]
    simp only [select, checkTrials, failed, Bool.false_and]
    rw [map_eq_bind_pure_comp]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm

/-- Sample the as-yet-unseen canonical SHAKE words, retaining every earlier
read. The real indexed wallet and signer run once for the original and make
all T physical passes if its accepted root is free. The actual original,
first accepted replacement, and all final physical logs are returned. -/
noncomputable def actualCompletion (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (prior : BindingDigest → Option Prefix128) (accepted : A → Bool) (root : A → BindingDigest)
    (T : Nat) (logs : Logs honest) : ProbComp ((A × Option (Prefix128 × A)) × Logs honest) := do
  let c ← drawWords
  let xs ← $ᵗ (Fin T → Prefix128)
  fixedPublic sha (joinedShake outside (filled prior c))
    (runWallet keys (originalAndTrials P accepted root prior xs) logs)

/-- The retained center's actual all-trials physical continuation obeys the
finite miss bound, even though no retry occurs on rejected or pinned centers.
The mass ranges over the original free table, indexed signer, common private
tape, and all candidate words. -/
theorem actualCompletion_miss (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A)
    (prior : BindingDigest → Option Prefix128) (accepted : A → Bool) (root : A → BindingDigest)
    (q h T : Nat) (budget : IsQueryBoundP P asksShake q) (logs : Logs honest) :
    let good := fun a => accepted a && (prior (root a)).isNone
    Pr{let z ← actualCompletion keys sha outside P prior accepted root T logs}[good z.1.1 = true ∧ z.1.2 = none] ≤
      (((q+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) +
        searchTail (Fintype.card Prefix128) h T := by
  intro good
  let check := fun z : A × Signing.Log P256Scalar (SignRequest honest) => accepted z.1
  let pick := fun z : A × Signing.Log P256Scalar (SignRequest honest) => root z.1
  let physical := actualCompletion keys sha outside P prior accepted root T logs
  let predicted := run keys sha outside P prior check pick T logs
  have law : ((fun z => missed good z.1) <$> physical) =ᵈ
      (missed (fun z => good z.1) <$> (Prod.fst <$> predicted)) := by
    rw [show predicted = run keys sha outside P prior check pick T logs from rfl, run_drive]
    simp only [physical, actualCompletion, map_bind]
    apply OracleComp.EvalDistEq.bind_congr_of_support
    intro c _
    apply OracleComp.EvalDistEq.bind_congr_of_support
    intro xs _
    exact fixed_bad keys sha outside P prior accepted root c xs logs
  have scored := law.prEvent_eq (· = true)
  simp only [prEvent_map, missed, Bool.and_eq_true, Option.isNone_iff_eq_none] at scored
  rw [← show physical = actualCompletion keys sha outside P prior accepted root T logs from rfl, scored]
  exact run_miss keys sha outside P prior check pick q h T budget logs

end DeviceBinding.AnonymousEnrollment.Search

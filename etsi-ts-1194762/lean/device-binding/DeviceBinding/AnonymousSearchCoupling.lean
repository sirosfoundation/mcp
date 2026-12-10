-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchSchedule
import DeviceBinding.AnonymousSearchTrials

/-! The fixed-view counted scheduler forwards the same operations as the
all-trials indexed continuation whenever the retained original selected a
fresh coordinate. Equality is established before interpreting the physical
signer, so every handle's suffix is preserved. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.ShakeFork Signing.ReplayAuxiliary
variable {honest : Nat} {A Z Q : Type}

/-- Execute the same complete open pass at each supplied oracle view, while
threading the physical memo. -/
def memoRows (passes : Q → OracleComp (IndexedReplies honest) Z) :
    (n : Nat) → (Fin n → Q) → IndexedMemo honest → OracleComp (IndexedPhysical honest) (Fin n → Z)
  | 0, _, _ => pure Fin.elim0
  | n+1, inputs, memo => do
    let (a,next) ← Signing.forwardTapePass (passes (inputs 0)) memo
    let rest ← memoRows passes n (fun i => inputs i.succ) next
    pure (Fin.cons a rest)

theorem readFin_forward (passes : Q → OracleComp (IndexedReplies honest) Z) (n : Nat)
    (inputs : Fin n → Q) (memo : IndexedMemo honest) (count : Nat) :
    (fun z => z.1.1) <$> (simulateQ Signing.Table.forward
      ((simulateQ (Signing.countedFixedTapePass passes) (EagerRestrict.readFin n inputs)).run
        (memo.1,count))).run memo.2 = memoRows passes n inputs memo := by
  induction n generalizing memo count with
  | zero => simp [EagerRestrict.readFin, memoRows]
  | succ n ih =>
    have step : (Signing.countedFixedTapePass passes (.inr (inputs 0))).run (memo.1,count) =
        (fun z => (z.1,z.2,count+1)) <$> (Signing.fixedTapePass (passes (inputs 0))).run memo.1 := rfl
    simp only [EagerRestrict.readFin, memoRows, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      step, Signing.forwardTapePass, simulateQ_map, StateT.run_map, map_bind, bind_map_left,
      bind_pure_comp, Functor.map_map]
    apply bind_congr
    rintro ⟨⟨a,world⟩,cache⟩
    have mapped := congrArg (fun p : OracleComp (IndexedPhysical honest) (Fin n → Z) => (fun tail : Fin n → Z => (Fin.cons a tail : Fin (n+1) → Z)) <$> p)
      (ih (fun i => inputs i.succ) (world,cache) (count+1))
    simpa only [Functor.map_map, Function.comp_def] using mapped

theorem resolve_shakeStep (sha : ByteArray → BindingDigest) (base : ByteArray → Prefix128)
    (k : ByteArray) (w : Prefix128) (P : OracleComp (WalletClient honest) A) :
    simulateQ (resolve (answersAt sha base)) (simulateQ (shakeStep k w) P) =
      simulateQ (resolve (answersAt sha (Function.update base k w))) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    rcases t with p | ((j | ⟨d,msg⟩) | j)
    · simp [shakeStep, resolve, ih]
    · simp [shakeStep, resolve, answersAt, ih]
    · simp [shakeStep, resolve, answersAt, ih]
    · by_cases eq : j = k
      · simp [shakeStep, resolve, answersAt, eq, ih]
      · simp [shakeStep, resolve, answersAt, eq, ih]

private theorem openPass_shakeStep (sha : ByteArray → BindingDigest) (base : ByteArray → Prefix128)
    (k : ByteArray) (w : Prefix128) (P : OracleComp (WalletClient honest) A) :
    openPass (answersAt sha base) (simulateQ (shakeStep k w) P) =
      openPass (answersAt sha (Function.update base k w)) P := by
  simp only [openPass, resolve_shakeStep]

/-- At fixed public functions, every trial in the real open-wallet loop is
exactly its counted forward pass on the modified public view. This includes
unchanged words, trials after success, and updates to the shared memo. -/
theorem collectTrials_forward (sha : ByteArray → BindingDigest) (base : ByteArray → Prefix128)
    (P : OracleComp (WalletClient honest) A) (k : BindingDigest) (T : Nat) (words : Fin T → Prefix128)
    (memo : IndexedMemo honest) :
    simulateQ (resolve (answersAt sha base)) (collectTrials P k T words memo) =
      (fun rows i => (rows i).1) <$> memoRows
        (fun w => openPass (answersAt sha (Function.update base (ShakeProjection.address k) w)) P)
        T words memo := by
  induction T generalizing memo with
  | zero =>
    simp only [collectTrials, memoRows, simulateQ_pure, map_pure]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [collectTrials, memoRows, simulateQ_bind, indexedTapePass_fixed, openPass_shakeStep,
      map_bind, map_pure, simulateQ_pure]
    apply bind_congr
    rintro ⟨⟨a,log⟩,next⟩
    simp only [ih, bind_pure_comp, Functor.map_map]
    apply congrArg (fun f => f <$> memoRows _ n _ next)
    funext rest i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

def filled (prior : BindingDigest → Option Prefix128) (free : DigestWords) : DigestWords :=
  fun k => (prior k).getD (free k)

private theorem memoRows_comp {X : Type} (passes : Q → OracleComp (IndexedReplies honest) Z)
    (f : X → Q) (T : Nat) (xs : Fin T → X) (memo : IndexedMemo honest) :
    memoRows passes T (fun i => f (xs i)) memo = memoRows (passes ∘ f) T xs memo := by
  induction T generalizing memo with
  | zero => rfl
  | succ n ih =>
    simp only [memoRows, Function.comp_apply]
    apply bind_congr
    rintro ⟨a,next⟩
    rw [ih (fun i => xs i.succ) next]

private theorem fresh_scoring (prior : BindingDigest → Option Prefix128) (accepted : A → Bool)
    (root : A → BindingDigest) (k : BindingDigest) (a : A) (fresh : prior k = none) (different : Bool) :
    (different && (accepted a && (prior (root a)).isNone) && decide (root a = k)) =
      (different && accepted a && decide (root a = k)) := by
  by_cases same : root a = k <;> simp [same, fresh]

/-- At each retained eligible center, the all-trials continuation is the
counted scheduler's suffix as an open physical oracle program. Consequently
its actual forwarded calls, including any calls after the chosen candidate,
give precisely the same per-handle logs in either interpreter. -/
theorem completeTrials_counted (sha : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (P : OracleComp (WalletClient honest) A) (accepted : A → Bool) (root : A → BindingDigest)
    (prior : BindingDigest → Option Prefix128) (c : DigestWords)
    (original : A × Signing.Log P256Scalar (SignRequest honest)) (fresh : prior (root original.1) = none)
    (T : Nat) (xs : Fin T → Prefix128) (memo : IndexedMemo honest) (count : Nat) :
    let k := root original.1
    let base := joinedShake outside (filled prior c)
    let passes := fun table => openPass (answersAt sha (joinedShake outside table)) P
    let inputs := fun i => filled prior (Function.update c k (xs i))
    let good := fun z : A × Signing.Log P256Scalar (SignRequest honest) => accepted z.1 && (prior (root z.1)).isNone
    simulateQ (resolve (answersAt sha base)) (completeTrials P accepted root k (c k) xs memo) =
      (fun z => (checkTrials good (fun u => root u.1) c original xs z.1.1).2.map
        (fun found => (found.1,found.2.1))) <$>
       (simulateQ Signing.Table.forward
        ((simulateQ (Signing.countedFixedTapePass passes) (EagerRestrict.readFin T inputs)).run
           (memo.1,count))).run memo.2 := by
  intro k base passes inputs good
  let project := fun rows : Fin T → A × Signing.Log P256Scalar (SignRequest honest) =>
    (checkTrials good (fun u => root u.1) c original xs rows).2.map (fun found => (found.1,found.2.1))
  have read := congrArg (fun p : OracleComp (IndexedPhysical honest) _ => project <$> p)
    (readFin_forward passes T inputs memo count)
  simp only [Functor.map_map] at read
  rw [read]
  let cell := fun w => filled prior (Function.update c k w)
  have changeAt (w : Prefix128) : joinedShake outside (cell w) =
      Function.update base (ShakeProjection.address k) w := by
    change joinedShake outside (fun j => (prior j).getD (Function.update c k w j)) = _
    rw [prefix_update prior c k w fresh, joinedShake_update]
    rfl
  rw [show inputs = fun i => cell (xs i) from rfl, memoRows_comp]
  have passEq : passes ∘ cell = fun w => openPass (answersAt sha (Function.update base (ShakeProjection.address k) w)) P := by
    funext w
    simp only [Function.comp_apply, passes, changeAt]
  rw [passEq, completeTrials, simulateQ_map, collectTrials_forward, Functor.map_map]
  apply congrArg (fun f => f <$> _)
  funext rows
  dsimp only [project, checkTrials, good, Function.comp_apply]
  have test : (fun i => decide (xs i ≠ c k) && (accepted (rows i).1 && (prior (root (rows i).1)).isNone)
      && decide (root (rows i).1 = k)) =
      (fun i => decide (xs i ≠ c k) && accepted (rows i).1 && decide (root (rows i).1 = k)) := by
    funext i
    exact fresh_scoring prior accepted root k _ fresh _
  rw [show k = root original.1 from rfl] at test
  rw [test]
  simp only [Option.map_map]
  rfl

end DeviceBinding.AnonymousEnrollment.Search

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestShakePass

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon

set_option linter.unusedSimpArgs false

variable {honest : Nat} {Q A E : Type}

/-- Retain all original and replay outputs; each subsequent view index may
depend on every prior physical pass's output and logical history. -/
def indexedCollect (pick : Nat → List E → Q) : Nat → Nat → List E →
    OracleComp (unifSpec + rerunSpec Q E) (List E)
  | 0, _, prev => pure prev
  | t+1, j, prev => do
    let row ← (unifSpec + rerunSpec Q E).query (.inr (pick j prev))
    indexedCollect pick t (j+1) (row::prev)

def evalCollect (F : Q → E) (pick : Nat → List E → Q) : Nat → Nat → List E → List E
  | 0, _, prev => prev
  | t+1, j, prev => evalCollect F pick t (j+1) (F (pick j prev)::prev)

private theorem countedCollect (F : Q → E) (pick : Nat → List E → Q)
    (T j : Nat) (prev : List E) (count : Nat) :
    (simulateQ ((coins : QueryImpl unifSpec (StateT Nat ProbComp)) + counted F)
      (indexedCollect pick T j prev)).run count = pure (evalCollect F pick T j prev,count + T) := by
  induction T generalizing count j prev with
  | zero => rfl
  | succ t ih =>
    have step : (counted F (pick j prev)).run count = pure (F (pick j prev),count+1) := rfl
    simp only [indexedCollect,evalCollect,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,
      QueryImpl.add_apply_inr,step,pure_bind]
    rw [ih]
    congr 2
    omega

local notation "Row" => A × WalletLog honest

private theorem fixedCollect (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (views : Q → (ByteArray → ByteArray) × OracleComp (WalletClient honest) A)
    (pick : Nat → List Row → Q) (T j : Nat) (prev : List Row) (world : fixedTape.World) (count : Nat) :
    let runs := fun q => signedPass (sha ∘ (views q).1) tab (simulateQ (nativeAt shake) (views q).2)
    (fun z => (z.1,z.2.1)) <$> (simulateQ ((coins : QueryImpl unifSpec (StateT (fixedTape.World × Nat) ProbComp)) +
      fixedTape.rerun runs) (indexedCollect pick T j prev)).run (world,count) =
    simulateQ (Signing.Table.fixed shake) (openCollect sha tab (fun j rows => views (pick j rows)) T j prev world) := by
  intro runs
  induction T generalizing count j prev world with
  | zero => rfl
  | succ t ih =>
    let q := pick j prev
    have step : (fixedTape.rerun runs q).run (world,count) =
        (fun z => (z.1,z.2,count+1)) <$> (fixedTape.runWorld runs q).run world := by
      simp [ResetPolicy.rerun,ResetPolicy.runWorld,StateT.run_bind,StateT.run_map,Functor.map_map]
    simp only [indexedCollect,openCollect,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,
      QueryImpl.add_apply_inr,map_bind,openPass_fixed]
    rw [step,bind_map_left]
    exact bind_congr fun z => ih (j+1) (z.1::prev) z.2 (count+1)

/-- The whole physically computed sequence at fixed SHA, SHAKE and indexed
signatures has the eager common-wallet-tape law required for line counting.
A pass-selected fork does not independently resample the original. -/
theorem openCollect_eager [Finite Q] (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply) (views : Q → (ByteArray → ByteArray) × OracleComp (WalletClient honest) A)
    (pick : Nat → List Row → Q) (T : Nat) :
    let runs := fun q => signedPass (sha ∘ (views q).1) tab (simulateQ (nativeAt shake) (views q).2)
    (Prod.fst <$> simulateQ (Signing.Table.fixed shake)
      (openCollect sha tab (fun j rows => views (pick j rows)) T 0 [] fixedTape.empty)) =ᵈ
      ((fun F => evalCollect F pick T 0 []) <$> fixedTape.eagerTable runs) := by
  intro runs
  have law := (fixedTape.attempt_eagerTable runs (indexedCollect pick T 0 [])).map Prod.fst
  rw [← fixedCollect sha shake tab views pick T 0 [] fixedTape.empty 0]
  simpa only [ResetPolicy.attempt,runs,Functor.map_map,map_bind,countedCollect,map_pure,bind_pure_comp] using law

/-- The selected sequence in the genuine byte-signing challenger is jointly
distributed as the sequence read from one eager wallet family, after a common
prefill for signing and SHAKE. The prefill address choices work for every
external SHA world; every pass shares its wallet tape with the original. -/
theorem walletCollect_eagerFamily {W : Type} [Finite W] [Finite Q]
    (sha : W → ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (views : W → Q → (ByteArray → ByteArray) × OracleComp (WalletClient honest) A)
    (pick : W → Nat → List Row → Q) (T : Nat) (logs : W → Logs honest) (initial : LocalShakeCache) :
    ∃ (signedAddrs : List (Key honest)) (shakeAddrs : Cache honest → List ByteArray), ∀ w,
      (do let s ← Signing.Table.prefill (draw keys) signedAddrs (fun _ => none)
          let t ← Signing.Table.prefill (fun _ => $ᵗ Prefix128) (shakeAddrs s) initial
          let family ← fixedTape.eagerTable (fun q => signedPass ((sha w) ∘ (views w q).1)
            (fun k => (s k).getD none) (simulateQ (nativeAt (fun k => (t k).getD 0)) (views w q).2))
          pure (evalCollect family (pick w) T 0 [])) =ᵈ
      ((fun z => z.1.1.1) <$> fixedRun (sha w) keys (compiled
        (walletCollect (fun j rows => views w (pick w j rows)) T 0 [] fixedTape.empty initial)
        (fun _ => none)) (logs w)) := by
  obtain ⟨addresses,shakes,law⟩ := walletCollect_fixedTables sha keys (fun w j rows => views w (pick w j rows))
    T logs fixedTape.empty initial
  refine ⟨addresses,shakes,fun w => ?_⟩
  have projected := (law w).map Prod.fst
  simp only [map_bind,Functor.map_map] at projected
  refine EvalDistEq.trans ?_ projected
  apply _root_.EvalDistEq.bind_right
  intro s
  apply _root_.EvalDistEq.bind_right
  intro t
  rw [bind_pure_comp]
  exact (openCollect_eager (sha w) (fun k => (t k).getD 0) (fun k => (s k).getD none)
    (views w) (pick w) T).symm

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

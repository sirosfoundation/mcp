-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredOriginalLog
import DeviceBinding.AnonymousDigestShakeFamily
import DeviceBinding.AnonymousDigestOriginalMarginal

/-! # The fresh native pass at a shared resolved wallet and signer table -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest : Nat} {A B C : Type}

private theorem openPass_first_projection (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply) (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A)
    (project : A × WalletLog honest → C) :
    simulateQ (Signing.Table.fixed shake) ((project ∘ Prod.fst) <$> openPass sha tab route P fixedTape.empty) =
      (fun z => project (z.1,z.2.2)) <$> (simulateQ (walletFixed (sha ∘ route) shake tab) P).run (0,[]) := by
  rw [simulateQ_map, openPass_fixed]
  let first := signedPass (sha ∘ route) tab (simulateQ (nativeAt shake) P)
  let w : FixedTape.tapeSpec.QueryCache := ∅
  let cursor : FixedTape.Cursor := fun _ => 0
  have draw := FixedTape.run'_simulateQ_answer_of_fresh first w cursor (fun _ _ _ => rfl)
  rw [Functor.map_map]
  change (project ∘ Prod.fst) <$> (simulateQ FixedTape.answer first).run (w,cursor) = _
  calc
    _ = project <$> (simulateQ FixedTape.answer first).run' (w,cursor) :=
      (Functor.map_map Prod.fst project _).symm
    _ = project <$> first := congrArg (fun q => project <$> q) draw
    _ = _ := by simp only [first, signedPass, ← fixed_native, Functor.map_map, Function.comp_def]

theorem fixedCompiled_map (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Requests honest) A) (f : A → B) (c : Cache honest) (logs : Logs honest) :
    fixedRun sha keys (compiled (f <$> P) c) logs =
      (fun z => ((f z.1.1,z.1.2),z.2)) <$> fixedRun sha keys (compiled P c) logs := by
  simp only [fixedRun,compiled,run,simulateQ_map,StateT.run_map]

/-- Compare the returned logical logs and values of two native first passes
using the same finite jointly prefilled signature and SHAKE environments.
Fixed-table equivalence is proved at the ordinary wallet interfaces. -/
theorem firstWalletPass_map_law (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A) (Q : OracleComp (WalletClient honest) B)
    (f : A × WalletLog honest → C) (g : B × WalletLog honest → C) (initial : LocalShakeCache) (logs : Logs honest)
    (same : ∀ shake tab, (fun z => f (z.1,z.2.2)) <$> (simulateQ (walletFixed (sha ∘ route) shake tab) P).run (0,[]) =ᵈ
      (fun z => g (z.1,z.2.2)) <$> (simulateQ (walletFixed (sha ∘ route) shake tab) Q).run (0,[])) :
    (fun z => f z.1.1.1) <$> fixedRun sha keys (compiled (walletPass route P fixedTape.empty initial) (fun _ => none)) logs =ᵈ
      (fun z => g z.1.1.1) <$> fixedRun sha keys (compiled (walletPass route Q fixedTape.empty initial) (fun _ => none)) logs := by
  let physical : Bool → OracleComp (Requests honest) C := fun b =>
    if b then (f ∘ Prod.fst) <$> walletPass route P fixedTape.empty initial
    else (g ∘ Prod.fst) <$> walletPass route Q fixedTape.empty initial
  obtain ⟨addresses,law⟩ := compiled_resolvedFamily (fun _ : Bool => sha) keys physical (fun _ => logs)
  have left := law true
  have right := law false
  change _ =ᵈ (fun z => z.1.1) <$> fixedRun sha keys (compiled (physical true) (fun _ => none)) logs at left
  change _ =ᵈ (fun z => z.1.1) <$> fixedRun sha keys (compiled (physical false) (fun _ => none)) logs at right
  simp only [physical, ite_true, fixedCompiled_map, Functor.map_map, Function.comp_def] at left
  simp only [physical, Bool.false_eq_true, ite_false, fixedCompiled_map, Functor.map_map, Function.comp_def] at right
  refine left.symm.trans (EvalDistEq.trans ?_ right)
  apply _root_.EvalDistEq.bind_right
  intro sigs
  let tab := fun k => (sigs k).getD none
  let openBody : Bool → OracleComp ShakeProjection.RawShake C := fun b =>
    if b then (f ∘ Prod.fst) <$> openPass sha tab route P fixedTape.empty
    else (g ∘ Prod.fst) <$> openPass sha tab route Q fixedTape.empty
  have expanded (b : Bool) : simulateQ (resolved sha tab) (physical b) =
      Signing.Table.run (fun _ => $ᵗ Prefix128) (openBody b) initial := by
    cases b <;> simp [physical, openBody, walletPass_open, Signing.Table.run, simulateQ_map, StateT.run_map, Functor.map_map]
  change simulateQ (resolved sha tab) (physical true) =ᵈ simulateQ (resolved sha tab) (physical false)
  rw [expanded true, expanded false]
  obtain ⟨shakeAddrs,shakeLaw⟩ := shake_footprint openBody initial
  refine (shakeLaw true).symm.trans (EvalDistEq.trans ?_ (shakeLaw false))
  apply _root_.EvalDistEq.bind_right
  intro shake
  simp only [openBody, Bool.false_eq_true, ↓reduceIte, openPass_first_projection]
  exact same _ _

private theorem resolved_reachable (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (P : OracleComp (Requests honest) A) {z : A} (seen : z ∈ support (simulateQ (resolved sha tab) P)) :
    z ∈ support P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using seen
  | query_bind q cont ih =>
    rw [simulateQ_bind, mem_support_bind_iff] at seen
    obtain ⟨answer, _, next⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer next⟩

private theorem allPasses_last {limbs : Nat} (reps : Nat) (P : OracleComp (WalletClient honest) A)
    (pick : Nat → List (A × WalletLog honest) → ReplayPass limbs)
    (T j : Nat) (older : A × WalletLog honest) (previous : List (A × WalletLog honest))
    (tape : fixedTape.World) (initial : LocalShakeCache)
    {z : List (A × WalletLog honest) × fixedTape.World × LocalShakeCache}
    (seen : z ∈ support (allPasses reps P pick T j (previous ++ [older]) tape initial)) :
    z.1.getLast? = some older := by
  induction T generalizing j previous tape initial with
  | zero =>
    simp only [allPasses, support_pure, Set.mem_singleton_iff] at seen
    simp [seen]
  | succ k ih =>
    simp only [allPasses, mem_support_bind_iff] at seen
    obtain ⟨route, _, ⟨row,nextTape,nextShake⟩, _, reached⟩ := seen
    exact ih _ (row::previous) nextTape nextShake reached

private theorem originalRetained_resolved {limbs : Nat} (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (reps : Nat) (P : OracleComp (WalletClient honest) A) (pick : Nat → List (A × WalletLog honest) → ReplayPass limbs)
    (first : pick 0 [] = .original) (T : Nat) (initial : LocalShakeCache) (project : Option (A × WalletLog honest) → C) :
    simulateQ (resolved sha tab) ((fun z => project z.1.getLast?) <$> allPasses reps P pick (T+1) 0 [] fixedTape.empty initial) =ᵈ
      simulateQ (resolved sha tab) ((fun z => project (some z.1)) <$> walletPass (replayAddress 0) P fixedTape.empty initial) := by
  simp only [allPasses, first, ReplayPass.address, ReplayPass.wallet, pure_bind, simulateQ_map, map_bind, simulateQ_bind]
  rw [map_eq_bind_pure_comp]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  rintro ⟨row,tape,cache⟩ _
  rw [map_eq_bind_pure_comp]
  let suffix := allPasses reps P pick T 1 [row] tape cache
  change (simulateQ (resolved sha tab) suffix >>= _) =ᵈ pure (project (some row))
  refine (OracleComp.EvalDistEq.bind_congr_of_support _ (g := fun _ => pure (project (some row))) ?_).trans
    (OracleComp.EvalDistEq.bind_const _ _)
  intro z reached
  have seen := resolved_reachable _ _ _ reached
  have retained := allPasses_last reps P pick T 1 row [] tape cache seen
  simp only [Function.comp_apply, retained]
  exact EvalDistEq.rfl

/-- Later pass selection, including fallback after rejection, leaves the
first native row's full returned value and logical signing log unchanged. -/
theorem allPasses_first_law {limbs : Nat} (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (reps : Nat) (P : OracleComp (WalletClient honest) A) (pick : Nat → List (A × WalletLog honest) → ReplayPass limbs)
    (first : pick 0 [] = .original) (T : Nat) (initial : LocalShakeCache) (logs : Logs honest)
    (project : Option (A × WalletLog honest) → C) :
    (fun z => project z.1.1.1.getLast?) <$>
        fixedRun sha keys (compiled (allPasses reps P pick (T+1) 0 [] fixedTape.empty initial) (fun _ => none)) logs =ᵈ
      (fun z => project (some z.1.1.1)) <$>
        fixedRun sha keys (compiled (walletPass (replayAddress 0) P fixedTape.empty initial) (fun _ => none)) logs := by
  let physical : Bool → OracleComp (Requests honest) C := fun b =>
    if b then (fun z => project z.1.getLast?) <$> allPasses reps P pick (T+1) 0 [] fixedTape.empty initial
    else (fun z => project (some z.1)) <$> walletPass (replayAddress 0) P fixedTape.empty initial
  obtain ⟨addresses,law⟩ := compiled_resolvedFamily (fun _ : Bool => sha) keys physical (fun _ => logs)
  have left := law true
  have right := law false
  change _ =ᵈ (fun z => z.1.1) <$> fixedRun sha keys (compiled (physical true) (fun _ => none)) logs at left
  change _ =ᵈ (fun z => z.1.1) <$> fixedRun sha keys (compiled (physical false) (fun _ => none)) logs at right
  simp only [physical, ite_true, fixedCompiled_map, Functor.map_map] at left
  simp only [physical, Bool.false_eq_true, ite_false, fixedCompiled_map, Functor.map_map] at right
  refine left.symm.trans (EvalDistEq.trans ?_ right)
  apply _root_.EvalDistEq.bind_right
  intro sigs
  exact originalRetained_resolved sha (fun k => (sigs k).getD none) reps P pick first T initial project

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

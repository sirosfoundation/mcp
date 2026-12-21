-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Decision

/-! A finite oracle program. Signing and verification are the two private
services. Local randomness, ordinary reads and the public wallet simulator
are interpreted against a single logical table. Programs receive neither
the current table nor a writable verification transcript. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev View (L N D k : ℕ) := Option (Option (Out L N D k) × Option Bool)
abbrev Simulation (L N D k : ℕ) (Raw : Type) :=
  Item L Raw → PluginNonce → Exposure.Tbl L N D →
    ProbComp (View L N D k × Exposure.Tbl L N D)
abbrev Signing (L : ℕ) (Raw : Type) :=
  Ask L Raw → Ledger L Raw → ProbComp (Option Signature × Ledger L Raw)

inductive Code (L N D k : ℕ) (Raw A : Type) : Type 1 where
  | done (a : A)
  | coins {X : Type} (p : ProbComp X) (next : X → Code L N D k Raw A)
  | sign (m : Ask L Raw) (next : Option Signature → Code L N D k Raw A)
  | verify (q : Query L N D k) (next : Bool → Code L N D k Raw A)
  | lookup (a : Hash L N D) (next : FieldWord → Code L N D k Raw A)
  | display (m : Item L Raw) (i : PluginNonce) (next : View L N D k → Code L N D k Raw A)

namespace Code
variable {L N D k : ℕ} {Raw A B : Type}

def budget : Code L N D k Raw A → ℕ → ℕ → Prop
  | .done _, _, _ => True
  | .coins _ f, s, v => ∀ y, budget (f y) s v
  | .sign _ f, s, v => 0 < s ∧ ∀ y, budget (f y) (s-1) v
  | .verify _ f, s, v => 0 < v ∧ ∀ y, budget (f y) s (v-1)
  | .lookup _ f, s, v => ∀ y, budget (f y) s v
  | .display _ _ f, s, v => ∀ y, budget (f y) s v

variable [DecidableEq (Address L N D)]
    (issue : Signing L Raw) (verifyCall : Verifier L N D k)
    (mock : Simulation L N D k Raw)
    (finish : A → Exposure.Tbl L N D → ProbComp B)

noncomputable def run : Code L N D k Raw A → Exposure.Tbl L N D → Ledger L Raw →
    ProbComp (B × Ledger L Raw)
  | .done a, t, j => (fun b => (b,j)) <$> finish a t
  | .coins p f, t, j => p >>= fun y => run (f y) t j
  | .sign m f, t, j => issue m j >>= fun y => run (f y.1) t y.2
  | .verify q f, t, j => (verifyCall q).run t >>= fun y => run (f y.1) y.2 j
  | .lookup a f, t, j => (roStep a).run t >>= fun y => run (f y.1) y.2 j
  | .display m i f, t, j => mock m i t >>= fun y => run (f y.1) y.2 j

end Code

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k) (x : BLSScalar)
    [DecidableEq (Address L N D)] {Raw : Type}
variable (issue : Signing L Raw) (mock : Simulation L N D k Raw)
    (q : Query L N D k) (t : Exposure.Tbl L N D) (j : Ledger L Raw)

/-- One actual call, a read of one of its addresses, a repeat, and a
deliberate rejection. Neither the repeated bit nor the table is reset. -/
noncomputable def exercise (i : Fin 4) :
    Code L N D k Raw (Bool × FieldWord × Bool × Bool) :=
  .verify q (fun a =>
    .lookup (key p q.1 hash pm q.2 i) (fun w =>
      .verify q (fun b =>
        .verify (negative p q) (fun c => .done (a,w,b,c)))))

omit [DecidableEq (Address L N D)] in
theorem exercise_budget (i : Fin 4) :
    Code.budget (exercise (Raw:=Raw) p hash pm q i) 0 3 := by simp [exercise,Code.budget]

abbrev inspectEnd {A : Type} (a : A) (c : Exposure.Tbl L N D) : ProbComp (A × Exposure.Tbl L N D) :=
  pure (a,c)

theorem exercise_law (i : Fin 4) :
    Code.run issue (check p hash pm x) mock inspectEnd (exercise p hash pm q i) t j =
    (do
      let z ← (fetch p hash pm q).run t
      let b := answer p hash pm x q z.1
      let y ← (fetch p hash pm (negative p q)).run z.2
      pure (((b,z.1 i,b,false),y.2),j)) := by
  rw [exercise,Code.run]
  rw [check_run,bind_map_left]
  apply OracleComp.bind_congr_of_forall_mem_support
  rintro ⟨w,c⟩ hw
  have E := (WordReader.collect_run_support (key p q.1 hash pm q.2) t hw).1
  have hc : (check p hash pm x q).run c = pure (answer p hash pm x q w,c) := by
    rw [check_run,fetch,WordReader.collect_run_cached _ c w E,map_pure]
  have read : (roStep (key p q.1 hash pm q.2 i)).run c = pure (w i,c) :=
    Socket.Derived.roStep_run_cached _ _ (E i)
  dsimp only
  rw [Code.run,read,pure_bind,Code.run,hc,pure_bind,Code.run]
  rw [check_run]
  simp only [bind_map_left,negative_answer,Code.run,inspectEnd,map_pure]

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager

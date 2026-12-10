-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayPass
import DeviceBinding.ShakeForkSigningTable

/-! Indexed ECDSA response-table law for adaptive schedules at a fixed
public SHA function. The cache key is the ordinal, handle and message.
Different handles use their respective secret, and the digest is computed
on the message alone. -/

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay
open Signing.ReplayAuxiliary SharedShaReplay.AuxiliaryCommon
set_option maxRecDepth 8192

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {honest : Nat} {A : Type}

abbrev IndexedPhysical (h : Nat) := Signing.SigningSpec P256Scalar (SignRequest h)
abbrev Response := Option (Signing.Signature P256Scalar)

noncomputable def reply (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (req : SignRequest honest) : ProbComp Response :=
  Signing.randomizedSign p256XModOrder p256Generator (keys req.1).val
    (InnerDigestSigning.p256Representative (sha req.2))

noncomputable def fixedSigner (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    QueryImpl (IndexedPhysical honest) (StateT (Logs honest) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr req => fun logs => (fun r => (r, logs.record req.1 req.2 r)) <$> reply keys sha req

/-- All cache misses reach the physical signer on the original (handle,message)
and update that handle's chronological log. -/
noncomputable def live (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (P : OracleComp (IndexedReplies honest) A) (cache : Signing.SigningCache P256Scalar (SignRequest honest))
    (logs : Logs honest) :=
  (simulateQ (fixedSigner keys sha) ((simulateQ Signing.Table.forward P).run cache)).run logs

theorem live_output (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (P : OracleComp (IndexedReplies honest) A) (cache : Signing.SigningCache P256Scalar (SignRequest honest))
    (logs : Logs honest) :
    (fun z => z.1.1) <$> live keys sha P cache logs =
      Signing.Table.run (fun k : Nat × SignRequest honest => reply keys sha k.2) P cache := by
  induction P using OracleComp.inductionOn generalizing cache logs with
  | pure _ => simp [live, Signing.Table.run]
  | query_bind t next ih =>
    simp only [live, Signing.Table.run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    cases t with
    | inl n =>
      have step : (Signing.Table.forward (F := P256Scalar) (Msg := SignRequest honest) (.inl n)).run cache =
          (fun v => (v,cache)) <$> ((IndexedPhysical honest).query (.inl n) : OracleComp (IndexedPhysical honest) _) := by
        simp [Signing.Table.forward, StateT.run_lift]
      simp only [step, simulateQ_map, simulateQ_spec_query, StateT.run_map, fixedSigner, StateT.run_lift,
        bind_assoc, pure_bind, Signing.Table.impl, bind_map_left]
      exact bind_congr fun v => ih v cache logs
    | inr k =>
      cases h : cache k with
      | some r =>
        have step : (Signing.Table.forward (F := P256Scalar) (Msg := SignRequest honest) (.inr k)).run cache = pure (r,cache) := by
          simp only [Signing.Table.forward, StateT.run, h]
        simp only [step, simulateQ_pure, StateT.run_pure, pure_bind]
        simpa [Signing.Table.impl, StateT.run, h] using ih r cache logs
      | none =>
        have step : (Signing.Table.forward (F := P256Scalar) (Msg := SignRequest honest) (.inr k)).run cache =
            (fun v => (v,Function.update cache k (some v))) <$>
              ((IndexedPhysical honest).query (.inr k.2) : OracleComp (IndexedPhysical honest) _) := by
          simp only [Signing.Table.forward, StateT.run, h]
          rfl
        simp only [step, simulateQ_map, simulateQ_spec_query, StateT.run_map, bind_map_left]
        simp only [fixedSigner, StateT.run, bind_map_left]
        simp only [Signing.Table.impl, h, bind_map_left]
        exact bind_congr fun r => ih r (Function.update cache k (some r)) _

/-- One finite set of addresses and one table supply any complete adaptive
indexed replay schedule. The probability law retains everything that the
program returns, including its logical observations on all passes. -/
theorem live_fixedSigningTable (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (P : OracleComp (IndexedReplies honest) A) (logs : Logs honest) :
    ∃ addresses : List (Nat × SignRequest honest),
      (Signing.Table.prefill (fun k : Nat × SignRequest honest => reply keys sha k.2)
          addresses (fun _ => none) >>= fun c =>
        simulateQ (Signing.Table.fixed (fun k => (c k).getD none)) P) =ᵈ
      ((fun z => z.1.1) <$> live keys sha P (fun _ => none) logs) := by
  obtain ⟨addresses, bound⟩ := Signing.Table.finiteKeys P
  refine ⟨addresses, ?_⟩
  rw [live_output]
  exact Signing.Table.fixedTable _ _ _ none bound

open SharedShaXmd Rewinding

abbrev PublicAnswers := (t : ReplayAux.Domain) → ReplayAux.Range t

def answersAt (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) : PublicAnswers
  | .inl (.inl k) => sha k
  | .inl (.inr (dst,msg)) => bbsScalarView (toFieldWord (fixedExpand sha msg dst))
  | .inr k => shake k

private def address : QueryImpl (IndexedPhysical honest)
    (StateT (Signing.PassLog P256Scalar (SignRequest honest)) (OracleComp (IndexedReplies honest)))
  | .inl n => StateT.lift ((IndexedReplies honest).query (.inl n))
  | .inr req => fun log => (fun r => (r, Signing.advanceLog log req r)) <$>
      ((IndexedReplies honest).query (.inr (log.1, req)) : OracleComp (IndexedReplies honest) _)

/-- The fixed external public answers resolve direct SHA, XMD and SHAKE.
The pass keeps its chronological logical signing log and opens the indexed
physical signing table, ready for the shared private tape. -/
def openPass (answers : PublicAnswers) (P : OracleComp (WalletClient honest) A) :
    OracleComp (IndexedReplies honest) (A × Signing.Log P256Scalar (SignRequest honest)) :=
  (fun z : A × Signing.PassLog P256Scalar (SignRequest honest) => (z.1,z.2.2)) <$>
    (simulateQ address (simulateQ (resolve answers) P)).run (0,[])

theorem indexedTapePass_fixed (answers : PublicAnswers) (P : OracleComp (WalletClient honest) A)
    (memo : IndexedMemo honest) :
    simulateQ (resolve answers) (indexedTapePass P memo) = Signing.forwardTapePass (openPass answers P) memo := by
  simp only [indexedTapePass, forwardTapePass_fixed, simulateQ_map, relay_fixed, openPass]
  rfl

/-- All views chosen by an adaptive bounded scheduler share the same
randomized ECDSA table and private coin tape. The returned pass count is
jointly preserved. The finite family of public views may be very large.
This is the fixed-physical-SHA analysis and includes all indexed handles. -/
theorem schedule_eager {Q B : Type} [Finite Q] (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest) (views : Q → PublicAnswers)
    (P : OracleComp (WalletClient honest) A)
    (alg : OracleComp (unifSpec + rerunSpec Q (A × Signing.Log P256Scalar (SignRequest honest))) B)
    (logs : Logs honest) :
    let passes := fun i => openPass (views i) P
    ∃ addresses : List (Nat × SignRequest honest),
      ((fun z => z.1.1) <$> live keys sha (Signing.fixedTapeSchedule passes alg) (fun _ => none) logs) =ᵈ
      (do let c ← Signing.Table.prefill (fun k : Nat × SignRequest honest => reply keys sha k.2)
            addresses (fun _ => none)
          let family ← fixedTape.eagerTable (fun i =>
            simulateQ (Signing.Table.fixed (fun k => (c k).getD none)) (passes i))
          (simulateQ ((Rewinding.coins : QueryImpl unifSpec (StateT Nat ProbComp)) + counted family) alg : StateT Nat ProbComp B).run 0) := by
  intro passes
  obtain ⟨addresses, law⟩ := live_fixedSigningTable keys sha (Signing.fixedTapeSchedule passes alg) logs
  refine ⟨addresses, law.symm.trans ?_⟩
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro c _
  rw [Signing.fixedTapeSchedule_fixed]
  exact fixedTape.attempt_eagerTable _ _

end DeviceBinding.AnonymousEnrollment.Search

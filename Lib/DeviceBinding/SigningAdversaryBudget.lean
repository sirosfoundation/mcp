-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningLiveTape

namespace DeviceBinding.Signing

open OracleComp OracleSpec Rewinding Star Socket

variable {F Point Msg Memo : Type}

private theorem signingLiftCoin_budget {A : Type} (pc : ProbComp A) :
    IsQueryBoundP (liftComp pc (SigningSpec F Msg)) (fun q => q.isRight = true) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
      rw [liftComp_bind]
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := SigningSpec F Msg) (.inl n)) >>= fun coin =>
          liftComp (next coin) (SigningSpec F Msg)) (fun q => q.isRight = true) 0
      rw [isQueryBoundP_query_bind_iff]
      simpa using ih

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : Fin m → PairSlot Chal)

/-- Pure initialization, the centre draw and scheduler preparation make no signing
queries. The strong-forgery adversary pays for the base pass and each capped replay. -/
theorem firstAcceptingSigningAdversary_budget [Field F] (q T per : ℕ) (Q : Point) (fallback : Msg)
    (initial : Point → Memo)
    (pass : Point → (Fin (q + m) → Chal) → Memo →
      OracleComp (SigningSpec F Msg) (RunOut m q Out × Memo))
    (target : (Fin (q + m) → Chal) → RunOut m q Out → Option (LateTarget Point Msg))
    (recover : Option (Out × ((i : Fin m) → Proof i)) → Option (Signature F))
    (hPer : ∀ key memo, IsQueryBoundP (pass Q key memo) (fun query => query.isRight = true) per) :
    IsQueryBoundP
      (lateForgeryReduction (firstAcceptingSigningClient S κ q T (fun key => pure (initial key))
        pass target recover) fallback Q)
      (fun query => query.isRight = true) ((T + 1) * per) := by
  let client := firstAcceptingSigningClient S κ q T (fun key => pure (initial key)) pass target recover
  have hOriginal : IsQueryBoundP (client.original Q) (fun query => query.isRight = true) per := by
    change IsQueryBoundP
      (signingCursorOriginal (fun key => pure (initial key))
        (liftComp ($ᵗ (Fin (q + m) → Chal)) (SigningSpec F Msg)) pass
        target (firstAcceptingAfterBase S κ q) Q) (fun query => query.isRight = true) per
    unfold signingCursorOriginal
    rw [pure_bind, show per = 0 + (per + (0 + 0)) by omega]
    refine isQueryBoundP_bind (signingLiftCoin_budget ($ᵗ (Fin (q + m) → Chal))) (fun centre _ => ?_)
    refine isQueryBoundP_bind (hPer centre (initial Q)) (fun answer _ => ?_)
    exact isQueryBoundP_bind (lookupCursor_signingBudget (firstAcceptingAfterBase S κ q centre answer.1))
      (fun _ _ => isQueryBoundP_pure _ _ _)
  have hReplay := cutoffLateClient_budget client (signingCursorFinished recover)
    (signingCursorNext pass recover) Q T per (signingCursorNext_budget pass recover Q per hPer)
  change IsQueryBoundP (lateForgeryReduction client fallback Q) (fun query => query.isRight = true) _
  unfold lateForgeryReduction
  rw [Nat.succ_mul, Nat.add_comm (T * per) per]
  refine isQueryBoundP_bind hOriginal (fun original _ => ?_)
  rw [← Nat.add_zero (T * per)]
  exact isQueryBoundP_bind (hReplay original.2) (fun _ _ => isQueryBoundP_pure _ _ _)

/-- The concrete reduction with the empty tape/cache forwards at most the
prover's per-pass signing budget times one base pass plus T replays. -/
theorem firstAcceptingLiveSigningAdversary_budget [Field F] [DecidableEq Msg]
    [DecidableEq H] [Inhabited Chal]
    (prover : Point → OracleComp (WithSigner H Chal F Msg) Out)
    (q T per : ℕ) (Q : Point) (fallback : Msg)
    (target : (Fin (q + m) → Chal) → RunOut m q (Out × Log F Msg) →
      Option (LateTarget Point Msg))
    (recover : Option ((Out × Log F Msg) × ((i : Fin m) → Proof i)) → Option (Signature F))
    (hPer : IsQueryBoundP (prover Q) (fun query => query.isRight = true) per) :
    IsQueryBoundP
      (lateForgeryReduction (firstAcceptingLiveSigningClient S prover κ q T target recover) fallback Q)
      (fun query => query.isRight = true) ((T + 1) * per) := by
  exact firstAcceptingSigningAdversary_budget (loggedSetting S) κ q T per Q fallback
    (fun _ => (fixedTape.empty, fun _ => none)) (signedStarPass S prover q) target recover
    (signedStarPass_budget S prover q Q per hPer)

end DeviceBinding.Signing

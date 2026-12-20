-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmIssuer
import DeviceBinding.SharpVecForward

/-! Forward signing queries unchanged, including unsuccessful attempts.
Only public state and the simulated oracle are passed to the reader. -/

namespace DeviceBinding.SharpVec.Tagged
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Honest Honest.Online
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw St H Out : Type} (p : Config L N D) (x : BLSScalar) (policy : Policy L Raw)
    [DecidableEq H]

def forward : QueryImpl (Program H Raw L) (StateT (State H) (OracleComp (SignerSpec L Raw))) :=
  fun i => match i with
    | .inl t => fun σ => liftComp ((roImpl t).run σ) (SignerSpec L Raw)
    | .inr ask => fun σ => do
        let r ← liftM ((SignerSpec L Raw).query (.inr ask))
        pure (r,σ)

theorem one_call (i : (Program H Raw L).Domain) (σ : State H) (calls : Ledger L Raw) :
    (simulateQ (signer p x policy) ((forward i).run σ)).run calls =
      (fun z => ((z.1,z.2.1),z.2.2)) <$> (phase p x policy i).run (σ,calls) := by
  rcases i with t | ask
  · have eq : (forward (Raw := Raw) (.inl t)).run σ =
        liftComp ((roImpl t).run σ) (SignerSpec L Raw) := rfl
    rw [eq,signer_lift]
    simp only [phase,StateT.run,map_bind,map_pure]
    rw [map_eq_bind_pure_comp]
    rfl
  · simp only [forward,StateT.run,simulateQ_bind,simulateQ_spec_query,
      signer,simulateQ_pure,phase,map_bind,map_pure]
    rfl

theorem forwarded (P : OracleComp (Program H Raw L) St) (σ : State H) (calls : Ledger L Raw) :
    (simulateQ (signer p x policy) ((simulateQ forward P).run σ)).run calls =
      (fun z => ((z.1,z.2.1),z.2.2)) <$>
        (simulateQ (phase p x policy) P).run (σ,calls) := by
  induction P using OracleComp.inductionOn generalizing σ calls with
  | pure _ => simp
  | query_bind i f ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    rw [one_call,bind_map_left,map_bind]
    exact bind_congr fun z => ih z.1 z.2.1 z.2.2

theorem forward_calls (P : OracleComp (Program H Raw L) St) (σ : State H) (s : ℕ)
    (hs : IsQueryBoundP P (fun t => t.isRight = true) s) :
    IsQueryBoundP ((simulateQ forward P).run σ) (fun t => t.isRight = true) s := by
  induction P using OracleComp.inductionOn generalizing σ s with
  | pure _ => simp
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at hs
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    rcases t with t | ask
    · change IsQueryBoundP ((liftComp ((roImpl t).run σ) (SignerSpec L Raw)) >>= _) _ _
      refine (isQueryBoundP_bind (n := 0) (m := s) (private_coins _) ?_).mono (Nat.zero_add _).le
      rintro ⟨v,τ⟩ _
      exact ih v τ s (by simpa using hs.2 v)
    · have hpos : 0 < s := by simpa using hs.1
      simp only [forward,StateT.run,bind_assoc,pure_bind]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr hpos, fun v => ih v σ (s-1) (by simpa using hs.2 v)⟩

variable (client : Wallet H L N D Raw St) (k : St → State H → ProbComp Out)

def report (params : Config L N D) : OracleComp (SignerSpec L Raw) Out := do
  let z ← (simulateQ forward (client params)).run (fun _ => none)
  liftComp (k z.1 z.2) (SignerSpec L Raw)

theorem report_law :
    challenge p x policy (report client k) = (do
      let z ← start p x policy client
      let y ← k z.1 z.2.1
      pure (y,z.2.2)) := by
  simp only [challenge,report,start,attempts,simulateQ_bind,StateT.run_bind,
    forwarded,bind_map_left,map_bind]
  refine bind_congr fun z => ?_
  rw [signer_lift,Functor.map_map,map_eq_bind_pure_comp]
  rfl

theorem report_calls (s : ℕ)
    (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    IsQueryBoundP (report client k p) (fun t => t.isRight = true) s := by
  unfold report
  exact isQueryBoundP_bind (n := s) (m := 0) (forward_calls (client p) _ s hs)
    (fun z _ => private_coins _)


end DeviceBinding.SharpVec.Tagged

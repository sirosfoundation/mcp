-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmBinder

/-! A genuinely live issuance phase. The client can read all four address
classes before the verifier nonce is sampled. Only the issuer challenger
sees the secret, failed signing draws and history. -/

namespace DeviceBinding.SharpVec.WithPm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Socket.Credential Honest Honest.Online OracleComp OracleSpec ENNReal
variable {Raw St Nonce : Type}
    (x : BLSScalar) (pol : Policy L Raw)
    [DecidableEq (Hash L N D)] [SampleableType Nonce]
    (client : Tagged.Wallet (Hash L N D) L N D Raw St)
    (encode : Nonce → PluginNonce)
    (P : Config L N D → St → Nonce →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

local notation "I" => Tagged.start p x pol client
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "T" => Blocks.trial Keys I (P p) Settings slots q
local notation "O" => Blocks.original Keys I (P p)

abbrev Run (L N D k : ℕ) (Raw Nonce : Type) :=
  (Log L Raw × Nonce × Saved L N D k) × ℕ

def History (s : ℕ) (log : Log L Raw) : Prop :=
  (∀ a ∈ log, Logged p x pol a.raw a.input.1 a) ∧ log.length ≤ s ∧
  ∃ (st : St) (σ : Tagged.State (Hash L N D)) (calls : Ledger L Raw),
    (st,σ,calls) ∈ support (Tagged.attempts p x pol client) ∧
    calls.length ≤ s ∧ log = successful p x pol calls

theorem history (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s)
    {r} (mem : r ∈ support T) : History p x pol client s r.1.1 := by
  simp only [Blocks.trial,mem_support_bind_iff,support_map] at mem
  obtain ⟨⟨st,σ,log⟩,h,n,_,z,_,rfl⟩ := mem
  obtain ⟨len,ledger,walk,budget,exactLog⟩ := Tagged.start_calls p x pol client s hs h
  exact ⟨Tagged.start_logged p x pol client h,len,st,σ,ledger,walk,budget,exactLog⟩

noncomputable def afterClient (st : St) (σ : Tagged.State (Hash L N D)) :
    ProbComp (Nonce × Saved L N D k) := do
  let t ← $ᵗ Nonce
  (fun r => (t,r.1)) <$>
    Blocks.attempts (Settings t) slots (Keys t) σ (P p st t) q

noncomputable def reporter (params : Config L N D) :
    OracleComp (SignerSpec L Raw) (Nonce × Saved L N D k) :=
  Tagged.report client (afterClient params hash pm encode P q) params

local notation "R" => reporter hash pm client encode P q

theorem report_law :
    challenge p x pol R = (fun r => (r.1.2,r.1.1)) <$> T := by
  have E : challenge p x pol R =
      challenge p x pol (Tagged.report client (afterClient p hash pm encode P q)) := by
    unfold challenge
    have a : R p = Tagged.report client (afterClient p hash pm encode P q) p := rfl
    rw [a]
  rw [E, Tagged.report_law]
  simp only [Blocks.trial,map_bind]
  refine bind_congr ?_
  rintro ⟨st,σ,log⟩
  simp only [afterClient,Functor.map_map,bind_assoc,bind_map_left]
  refine bind_congr ?_
  intro n
  rw [map_eq_bind_pure_comp]
  rfl

theorem calls (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    IsQueryBoundP (R p) (fun u => u.isRight = true) s :=
  Tagged.report_calls p client (afterClient p hash pm encode P q) s hs

theorem replay [Fintype Nonce]
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q) :
    (Blocks.project <$> T =ᵈ O) ∧
    Pr{let r ← T}[Accepted p (encode r.1.2.1) hash pm x r.1.2.2.1 ∧
      ¬ Blocks.collected (Settings r.1.2.1) slots r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord ∧
    expRuns T ≤ (q : ℝ≥0∞) + 9 := by
  refine ⟨Blocks.prefix_law Keys I (P p) Settings slots q
    (fun t => hash_key p (encode t) hash pm)
      (fun st t => (isQueryBoundP_congr_pred fun u => by cases u <;> rfl).mp (bound st t)),?_,?_⟩
  · have h := Blocks.prefix_missing Keys I (P p) Settings slots q
      (fun t => hash_key p (encode t) hash pm)
      (fun st t => (isQueryBoundP_congr_pred fun u => by cases u <;> rfl).mp (bound st t)) (fun t => mult p (encode t) hash pm)
      charges (fun _ t => Accepted p (encode t) hash pm x)
      (fun _ t o h => ((decision p (encode t) hash pm x o).mp h).1)
      (fun i j a b r u eq => inj (one_nonce p hash pm _ _ a b r u eq)) q₁
      (fun _ hz => Tagged.start_size p x pol client q₁
        ((isQueryBoundP_congr_pred fun u => by rcases u with (_ | _) | _ <;> rfl).mp hq) hz)
    refine h.trans (le_of_eq ?_)
    unfold Blocks.fee
    have e : (↑(1 : ℕ) * (↑(q+4) + ↑(4 : ℕ)) : ℝ≥0∞) = q + 8 := by push_cast; ring
    rw [e]
  · exact (Blocks.prefix_cost Keys I (P p) Settings slots q
      (fun t => mult p (encode t) hash pm)).trans (le_of_eq (by push_cast; ring))

end DeviceBinding.SharpVec.WithPm

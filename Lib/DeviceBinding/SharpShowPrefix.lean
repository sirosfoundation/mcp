-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmRecovery
import Socket.Credential.ExposureService

/-! One actual prefix, two disjoint ledgers. Replay preserves the original and the audit history while charging all earlier cache writes. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Socket.Credential Honest Honest.Online OracleComp OracleSpec ENNReal
variable {Raw St Nonce Audit : Type}
    (x : BLSScalar) (pol : Policy L Raw)
    [DecidableEq (Hash L N D)] [SampleableType Nonce]
    (client : Tagged.Wallet (Hash L N D) L N D Raw St)
    (real : St → Tagged.State (Hash L N D) → ProbComp (Audit × St × Tagged.State (Hash L N D)))
    (ideal : St → Tagged.State (Hash L N D) → ProbComp (St × Tagged.State (Hash L N D)))
    (encode : Nonce → PluginNonce)
    (P : Config L N D → St → Nonce →
      OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)


noncomputable def resume : ProbComp
    (St × Tagged.State (Hash L N D) × Audit × Log L Raw) := do
  let z ← Tagged.start p x pol client
  (fun r => (r.2.1,r.2.2,r.1,z.2.2)) <$> real z.1 z.2.1

local notation "I" => resume p x pol client real
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "T" => Blocks.trial Keys I (P p) Settings slots q
local notation "O" => Blocks.original Keys I (P p)


theorem history (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s)
    {r} (mem : r ∈ support T) : History p x pol client s r.1.1.2 ∧
      ∃ z ∈ support (Tagged.start p x pol client), ∃ y ∈ support (real z.1 z.2.1),
        r.1.1 = (y.1,z.2.2) := by
  simp only [Blocks.trial,mem_support_bind_iff,support_map] at mem
  obtain ⟨⟨st,σ,b,log⟩,h,n,_,z,_,rfl⟩ := mem
  simp only [resume,mem_support_bind_iff,support_map] at h
  obtain ⟨⟨s₀,t₀,l⟩,hi,⟨record,s₁,t₁⟩,hy,eq⟩ := h
  cases eq
  obtain ⟨len,ledger,walk,budget,exactLog⟩ := Tagged.start_calls p x pol client s hs hi
  exact ⟨⟨Tagged.start_logged p x pol client hi,len,_,_,ledger,walk,budget,exactLog⟩,
    _,hi,_,hy,rfl⟩

variable (q₁ : ℕ) (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)

include hq in
theorem capacity (b : ℕ)
    (limit : ∀ s t, CacheSize t q₁ → ∀ y ∈ support (real s t), CacheSize y.2.2 b)
    {v} (h : v ∈ support I) : CacheSize v.2.1 b := by
  simp only [resume,mem_support_bind_iff,support_map] at h
  obtain ⟨z,hz,y,hy,rfl⟩ := h
  exact limit _ _ (Tagged.start_size p x pol client q₁
    ((isQueryBoundP_congr_pred fun u => by rcases u with (_ | _) | _ <;> rfl).mp hq) hz) _ hy

include hq in
theorem replay [Fintype Nonce]
    (inj : Function.Injective encode) (b : ℕ)
    (limit : ∀ s t, CacheSize t q₁ → ∀ y ∈ support (real s t), CacheSize y.2.2 b)
    (bound : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q) :
    (Blocks.project <$> T =ᵈ O) ∧
    Pr{let r ← T}[Accepted p (encode r.1.2.1) hash pm x r.1.2.2.1 ∧
      ¬ Blocks.collected (Settings r.1.2.1) slots r.1.2.2.1 r.1.2.2.2] ≤
      (b : ℝ≥0∞) / Fintype.card Nonce +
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
      (fun i j a b r u eq => inj (one_nonce p hash pm _ _ a b r u eq)) b
      (fun _ hz => capacity p x pol client real q₁ hq b limit hz)
    refine h.trans (le_of_eq ?_)
    unfold Blocks.fee
    have e : (↑(1 : ℕ) * (↑(q+4) + ↑(4 : ℕ)) : ℝ≥0∞) = q + 8 := by push_cast; ring
    rw [e]
  · exact (Blocks.prefix_cost Keys I (P p) Settings slots q
      (fun t => mult p (encode t) hash pm)).trans (le_of_eq (by push_cast; ring))

end DeviceBinding.SharpVec.WithPm.Exposure

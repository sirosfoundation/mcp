-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowClient

/-! The provider sees the actual public reporting program. The same sampler discrepancy covers the union of its report branches. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online MeasureTheory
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

local notation "I" => resume p x pol client real
local notation "Keys" => (fun t => key p (encode t) hash pm)
local notation "Settings" => (fun t => setting p (encode t) hash pm)
local notation "T" => Blocks.trial Keys I (P p) Settings slots q
local notation "O" => Blocks.original Keys I (P p)



local notation "R" => reporter hash pm client ideal encode P q
noncomputable def risk :=
  Pr{let z ← challenge p x pol R}[ProviderWin p hash pm x encode z]

abbrev Kept (L N D k : ℕ) (Raw Nonce Audit : Type) :=
  ((Audit × Log L Raw) × Nonce × Saved L N D k) × ℕ

def erase (r : Kept L N D k Raw Nonce Audit) : Run L N D k Raw Nonce :=
  ((r.1.1.2,r.1.2),r.2)

variable [Fintype Nonce]
    (seed : AdmitsSeeds p pm pol)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P p st n) (· matches .inr _) q)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s)
    (b : ℕ) (limit : ∀ s t, CacheSize t q₁ → ∀ y ∈ support (real s t), CacheSize y.2.2 b)
    (fee : ℝ≥0∞)
    (cmp : ∀ s t, CacheSize t q₁ → Session.tv (Prod.snd <$> real s t) (ideal s t) ≤ fee)

include seed inj hq bound hs limit cmp in
theorem attribution :
    (Blocks.project <$> T =ᵈ O) ∧
    Pr{let r ← T}[Miss p hash pm x encode (erase r)] ≤
      (b : ℝ≥0∞) / Fintype.card Nonce +
        ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
        (risk p hash pm x pol client ideal encode P q + fee) ∧
    Pr{let z ← O}[Unsupported p hash pm x encode (z.1.2,z.2)] ≤
      Pr{let r ← T}[Miss p hash pm x encode (erase r)] ∧
    IsQueryBoundP (R p) (fun u => u.isRight = true) s ∧
    expRuns T ≤ (q : ℝ≥0∞) + 9 := by
  obtain ⟨law,missing,cost⟩ := replay p hash pm x pol client real encode P q q₁
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq)
    inj b limit
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (bound st n))
  refine ⟨law,?_,?_,calls p hash pm client ideal encode P q s hs,cost⟩
  · let : MeasurableSpace ((Nonce × Saved L N D k) × Log L Raw) := ⊤
    have d := (prEvent_le_prEvent_add_measureETVDist
      (projected p hash pm x pol client real encode P q) (challenge p x pol R)
      (ProviderWin p hash pm x encode) Measurable.of_discrete).trans
        (add_le_add le_rfl (distance p hash pm x pol client real ideal encode P q q₁
          ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq) fee cmp))
    rw [projected,prEvent_map] at d
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add missing d))
    intro r hr bad
    by_cases found : Blocks.collected (Settings r.1.2.1) slots r.1.2.2.1 r.1.2.2.2
    · refine .inr ((classify p _ hash pm x _ _ bad.1 found ?_).resolve_left bad.2)
      intro a mem
      have hist := (history p hash pm x pol client real encode P q s hs hr).1
      obtain ⟨adm,encoded⟩ := row p x pol _ _ a (hist.1 a mem)
      rw [encoded]
      exact seed _ _ adm
    · exact .inl ⟨bad.1,found⟩
  · rw [← law.prEvent_eq,prEvent_map]
    exact prEvent_mono _ _ _ fun r => unsupported_miss p hash pm x encode (erase r)

end DeviceBinding.SharpVec.WithPm.Exposure

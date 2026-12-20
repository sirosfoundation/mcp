-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowResources

/-! # A concrete upper bound for the exposure term

Each observer read can be relevant at most once per remaining round.
Each wallet can add at most three cells for later rounds. Rechecking
the packet uses the replies already stored by the wallet. -/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT S : Type} (p : Parameters) (pk : VectorKey)

theorem fee_le (i : Option Nonce) (t : PTable GT) (n : ℕ) (size : CacheSize t n) :
    fee p pk i t ≤ (n : ℝ≥0∞) / blsOrder := by
  classical
  cases i with
  | none => exact zero_le
  | some i =>
    have card : (Held.relevant p pk i t).card ≤ n := by
      have inc : (Held.relevant p pk i t) ⊆ Session.Held.occupied t :=
        Finset.filter_subset _ _
      have h := Session.Held.mem_occupied size
      obtain ⟨l,len,all⟩ := size
      refine (Finset.card_le_card inc).trans (le_trans ?_ (l.toFinset_card_le.trans len))
      exact Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (all x ((h x).mp hx)))
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr card) _

variable [DecidableEq (Address GT)]

theorem ledger_le (call : Call GT)
    (grow : ∀ i t n, CacheSize t n → ∀ z ∈ support (call i t), CacheSize z.2 (n+3))
    (a : List (Round GT S)) (s : S) (t : PTable GT) (n : ℕ) (h : CacheSize t n)
    {z} (hz : z ∈ support (play call a s t)) :
    Session.Held.ledger (fee p pk) z ≤
      ((a.length * (n + reads a) + 3 * a.length.choose 2 : ℕ) : ℝ≥0∞) / blsOrder := by
  induction a generalizing n s t z with
  | nil =>
    simp only [play,List.map_nil,Session.run,support_pure,Set.mem_singleton_iff] at hz
    subst z
    simp [Session.Held.ledger]
  | cons x a ih =>
    simp only [play,List.map_cons,Session.run,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨q,hq,y,hy,tail,ht,rfl⟩ := hz
    have old := (Session.observer_effect x.install s t hq).2 n h
    have future := ih _ _ _ (grow _ _ _ old y hy) ht
    simp only [Session.Held.ledger,List.map_cons,List.sum_cons]
    refine (add_le_add (fee_le p pk q.1 q.2.2 _ old) future).trans ?_
    rw [← ENNReal.add_div,← Nat.cast_add]
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
    rw [show reads (x :: a) = x.install.queries + reads a by simp [reads,Round.install],
      List.length_cons,Nat.choose_succ_succ,Nat.choose_one_right]
    generalize x.install.queries = v
    generalize a.length.choose 2 = u
    nlinarith [Nat.zero_le (reads a)]

end DeviceBinding.HonestShows

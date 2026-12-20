-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyCubicTrial
import DeviceBinding.SharpReplayNonce
import Socket.Credential.AverageVariation

/-! Average only over an independent nonce selected after the cache is
fixed. Each occupied logical address can participate in at most one
nonce class, across all three tags. The cover is used only for analysis.
No parser for the prior table, or injectivity of the digest, is required. -/

namespace DeviceBinding.SharpDate.Privacy.NonceContact
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open ENNReal Session

variable (p : Parameters) (d : Request) (hash : Digest) (prior : Finset Address)

open Classical in
noncomputable def atNonce (n : PluginNonce) : Finset Address :=
  prior.filter (fun a => ∃ c, c ≠ 0 ∧ Names p d n hash c a)

local notation "bucket" => atNonce p d hash prior

theorem mem_iff (n : PluginNonce) (a : Address) :
    a ∈ bucket n ↔ a ∈ prior ∧ ∃ c, c ≠ 0 ∧ Names p d n hash c a := by
  classical
  exact Finset.mem_filter

theorem covered (start : Honest.Table) (listed : ∀ a, (start a).isSome → a ∈ prior)
    (nonce : ProbComp PluginNonce) :
    Covered p d hash nonce start bucket := by
  intro n _ c nz a name hit
  exact (mem_iff p d hash prior n a).mpr ⟨listed a hit,c,nz,name⟩

theorem disjoint {n k : PluginNonce} (diff : n ≠ k) : Disjoint (bucket n) (bucket k) := by
  refine Finset.disjoint_left.mpr ?_
  intro a hn hk
  obtain ⟨_,u,_,hu⟩ := (mem_iff p d hash prior n a).mp hn
  obtain ⟨_,v,_,hv⟩ := (mem_iff p d hash prior k a).mp hk
  exact diff (names_unique p d n hash hu hv).1

variable {N : Type} [Fintype N] (encode : N → PluginNonce)

theorem total_cells (inj : Function.Injective encode) :
    (∑ i : N, (bucket (encode i)).card) ≤ prior.card := by
  classical
  let cells i := bucket (encode i)
  have noOverlap : (↑(Finset.univ : Finset N) : Set N).PairwiseDisjoint cells := by
    intro i _ j _ diff
    exact disjoint p d hash prior (fun e => diff (inj e))
  rw [← Finset.card_biUnion noOverlap]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
  exact ((mem_iff p d hash prior (encode i) a).mp hi).1

variable [SampleableType N]

private theorem uniform_average (nonce : ProbComp PluginNonce)
    (law : nonce =ᵈ (encode <$> ($ᵗ N))) (f : PluginNonce → ℝ≥0∞) :
    average nonce f =
      (∑ i : N, f (encode i)) * (Fintype.card N : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace PluginNonce := ⊤
  let : MeasurableSpace N := ⊤
  have E : average nonce f = average (encode <$> ($ᵗ N)) f := by
    simp only [average,lintegral_evalDist_eq_tsum,law.prEvent_eq]
  rw [E,underMap,average,MeasureTheory.lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample_singleton,Finset.sum_mul]

theorem cubic_average (nonce : ProbComp PluginNonce) (law : nonce =ᵈ (encode <$> ($ᵗ N)))
    (inj : Function.Injective encode) :
    cubicAllowance nonce bucket ≤
      (prior.card : ℝ≥0∞) / ((Fintype.card N : ℝ≥0∞) * (blsOrder : ℝ≥0∞)^3) := by
  rw [cubicAllowance,uniform_average encode nonce law,← ENNReal.sum_div,← Nat.cast_sum]
  have E := total_cells p d hash prior encode inj
  rw [div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv
    (.inl (by exact_mod_cast Fintype.card_pos.ne')) (.inl (ENNReal.natCast_ne_top _))]
  rw [mul_assoc,mul_comm ((blsOrder : ℝ≥0∞)^3)⁻¹]
  exact mul_le_mul' (by exact_mod_cast E) le_rfl

end DeviceBinding.SharpDate.Privacy.NonceContact

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayLoss

/-! Every actual public address determines at most one nonce, across
all three roles. In particular there is no factor three in the prior
fee. This uses exactly the DATE payload's injectivity at fixed request. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (hash : Digest)

theorem one_nonce (m n : PluginNonce) (o u : Packet) (i j : Fin 3)
    (h : key p d m hash o i = key p d n hash u j) : m = n := by
  fin_cases i <;> fin_cases j
  · exact congrArg Front.nonce (Address.holder.inj h).1
  · cases h
  · cases h
  · cases h
  · exact congrArg Front.nonce (Address.validity.inj h).1
  · cases h
  · cases h
  · cases h
  · exact congrArg DateRangePortStatement.nonce (d.payload_inj (Address.date.inj h)).1

variable (σ : Table)

def Occupied (n : PluginNonce) : Prop :=
  ∃ o i, (σ (key p d n hash o i)).isSome

theorem untouched (n : PluginNonce) (none : ¬ Occupied p d hash σ n) (o : Packet) :
    Fresh p d n hash σ o := by
  intro i
  by_contra clash
  exact none ⟨o,i,Option.isSome_iff_ne_none.mpr clash⟩

theorem prior_fee {N : Type} [Fintype N] [SampleableType N]
    (encode : N → PluginNonce) (inj : Function.Injective encode)
    (q₁ : ℕ) (size : CacheSize σ q₁) :
    Pr{let n ← $ᵗ N}[Occupied p d hash σ (encode n)] ≤
      (q₁ : ℝ≥0∞) / Fintype.card N := by
  classical
  obtain ⟨l,len,covered⟩ := size
  let hit (a : Address) (n : N) := ∃ o i, key p d (encode n) hash o i = a
  have one (a : Address) :
      Pr{let n ← $ᵗ N}[hit a n] ≤ (1 : ℝ≥0∞) / Fintype.card N := by
    rw [SampleableType.prEvent_uniformSample]
    refine ENNReal.div_le_div_right ?_ _
    norm_cast
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨o,i,hi⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨w,j,hj⟩ := (Finset.mem_filter.mp hv).2
    exact inj (one_nonce p d hash _ _ o w i j (hi.trans hj.symm))
  calc
    _ ≤ Pr{let n ← $ᵗ N}[∃ a ∈ l.toFinset, hit a n] := by
      refine prEvent_mono _ _ _ ?_
      rintro n ⟨o,i,h⟩
      exact ⟨_,List.mem_toFinset.mpr (covered _ h),o,i,rfl⟩
    _ ≤ ∑ a ∈ l.toFinset, Pr{let n ← $ᵗ N}[hit a n] := prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _ ∈ l.toFinset, (1 : ℝ≥0∞) / Fintype.card N :=
      Finset.sum_le_sum (fun a _ => one a)
    _ = (l.toFinset.card : ℝ≥0∞) / Fintype.card N := by
      simp only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
    _ ≤ _ := ENNReal.div_le_div_right
      (by exact_mod_cast (List.toFinset_card_le l).trans len) _

/-- Fixed arbitrary prior cache: the charge can use the probability
of actual contact on the original, instead of all occupied addresses. -/
theorem contact_missing [DecidableEq Address] (n : PluginNonce) (P : Prover)
    (q : ℕ) (x : BLSScalar) (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    Pr{let r ← trial p d n hash σ P q}[
      Accepted p d n hash x r.1.1 ∧ ¬ Found p d n hash r.1.1 r.1.2] ≤
      Pr{let z ← original p d n hash σ P}[
        Accepted p d n hash x z ∧ ¬ Fresh p d n hash σ z.1] + loss q := by
  have law := (original_law p d n hash σ P q bound).prEvent_eq
    (fun z => Accepted p d n hash x z ∧ ¬ Fresh p d n hash σ z.1)
  rw [prEvent_map] at law
  rw [← law]
  refine le_trans ?_ (add_le_add le_rfl (fresh_missing p d n hash σ P q x bound))
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono
  intro r h
  by_cases f : Fresh p d n hash σ r.1.1.1
  · exact .inr ⟨⟨h.1,f⟩,h.2⟩
  · exact .inl ⟨h.1,f⟩

end DeviceBinding.SharpDate.Replay

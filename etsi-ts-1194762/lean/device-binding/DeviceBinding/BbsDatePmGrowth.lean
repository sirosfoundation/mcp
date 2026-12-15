-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmNames

/-! # A single cache for the three tagged slots

Both directions preserve every entry. Any one invocation adds at
most the two old slot addresses and one PM address. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "Mask" => Pseudonym.Openings BLSScalar k
local notation "PairView" => BbsDate.Decorated (BbsDate.Packet L N Msg)
local notation "Triple" => Decorated (Packet L N k Msg)
open BbsDate.Config.Single
local notation "Coins₂" => BbsDate.Config.Single.Coins N
local notation "Result₃" => View L N k Msg
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "B" => BbsDate.setting (C.toConfig.ports e) C.toConfig.check
local notation "V" => setting (C.ports e) C.check

local notation "Full" => Cache Addresses FieldWord
open Credential.Session

def splitCache (t : Full) : State :=
  (fun a => t (embed a),fun x => t (.inr (1,x)))

theorem split_cache (τ : State) : splitCache (cache τ) = τ :=
  Prod.ext (funext (mapped τ)) rfl

theorem cache_split (t : Full) : cache (splitCache t) = t := by
  funext a
  rcases a with b|⟨j,b⟩
  · rfl
  · fin_cases j <;> rfl

theorem upToThree {τ : State} {v : Table} {σ : PMTable}
    (h₂ : p.ExtendsByTwo τ.1 v) (next : ∃ c, ∀ b, b ≠ c → σ b = τ.2 b)
    (n : ℕ) (size : CacheSize (cache τ) n) :
    CacheSize (cache (v,σ)) (n+3) := by
  classical
  obtain ⟨_,x,y,_,_,rest⟩ := h₂
  obtain ⟨c,last⟩ := next
  obtain ⟨l,len,cov⟩ := size
  refine ⟨embed x :: embed y :: Sum.inr (1,c) :: l,by simp; omega,?_⟩
  intro i hi
  simp only [List.mem_cons]
  by_cases hx : i = embed x
  · exact Or.inl hx
  by_cases hy : i = embed y
  · exact Or.inr (Or.inl hy)
  by_cases hc : i = Sum.inr (1,c)
  · exact Or.inr (Or.inr (Or.inl hc))
  refine Or.inr (Or.inr (Or.inr (cov i ?_)))
  have prior (a : BbsDate.Addresses) (e : i = embed a) :
      cache (v,σ) i = cache τ i := by
    rw [e,mapped,mapped]
    exact rest a (fun h => hx (by rwa [h] at e)) (fun h => hy (by rwa [h] at e))
  have eq : cache (v,σ) i = cache τ i := by
    rcases i with b|⟨j,b⟩
    · exact prior (0,b) rfl
    · fin_cases j
      · exact prior (1,b) rfl
      · exact last b (fun h => hc (by rw [h];rfl))
  rwa [← eq]

theorem finish_growth (τ : State) {z : Result L N Msg}
    (prefix_ok : p.ExtendsByTwo τ.1 z.2)
    (m : Mask) {u : Result₃} (out : u ∈ support (C.finish p w τ.2 z m))
    (n : ℕ) (size : CacheSize (cache τ) n) :
    CacheSize (cache u.2) (n+3) := by
  unfold finish at out
  split at out
  · rw [support_pure,Set.mem_singleton_iff] at out
    subst u
    exact C.upToThree p prefix_ok ⟨.empty,fun _ _ => rfl⟩ n size
  · unfold pmAt at out
    split at out
    · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at out
      obtain ⟨q,hq,rfl⟩ := out
      exact C.upToThree p prefix_ok ⟨_,(readPm _ _ hq).2.2⟩ n size
    · rw [support_pure,Set.mem_singleton_iff] at out
      subst u
      exact C.upToThree p prefix_ok ⟨.empty,fun _ _ => rfl⟩ n size

theorem real_growth (τ : State) (masks : ProbComp Mask)
    {u : Result₃} (out : u ∈ support (C.attempt p w masks τ))
    (n : ℕ) (size : CacheSize (cache τ) n) : CacheSize (cache u.2) (n+3) := by
  simp only [attempt,mem_support_bind_iff] at out
  obtain ⟨r,hr,m,_,out⟩ := out
  have pair : r.2 ∈ support (p.wallet w τ.1) := by
    rw [← C.forget p w,support_map]
    exact ⟨r,hr,rfl⟩
  exact C.finish_growth p (opened w r.1) τ (p.wallet_cache w _ pair) m out n size

end DeviceBinding.BbsDatePm.Config

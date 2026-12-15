-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmState
import DeviceBinding.BbsDateSequence

/-! # The typed three-entry wallet writes only in-scope addresses

This includes both forms of abort and rules out cross-nonce effects
without an observer writing additional cells. -/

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

variable (h : 1 ≤ k) (direct : Bool)
local notation "PairResult" => BbsDate.Config.Single.Result L N Msg

include h in
theorem different_nonce {q : C.toConfig.Single U} (diff : p.nonce ≠ q.nonce)
    (a : Addresses) (f : C.InScope p a) (g : C.InScope q a) : False := by
  obtain ⟨_,u⟩ := f
  obtain ⟨_,v⟩ := g
  exact diff (C.identifies p ⟨0,h⟩ u v).1

theorem embedded (a : BbsDate.Addresses) (sc : p.InScope a) :
    C.InScope p (embed a) := by
  obtain ⟨x,hx⟩ := sc
  refine ⟨fun _ => x,?_⟩
  rcases a with ⟨i,t⟩
  fin_cases i <;> exact hx

theorem outside (τ : State) (masks : ProbComp Mask)
    {z : Result₃} (out : z ∈ support (C.attempt p w masks τ))
    (a : Addresses) (no : ¬ C.InScope p a) : cache z.2 a = cache τ a := by
  simp only [attempt,prefixRun,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at out
  obtain ⟨_,⟨r,hr,v,hv,rfl⟩,m,_,out⟩ := out
  have pair : v ∈ support (p.wallet w τ.1) := by
    rw [BbsDate.Config.Single.wallet,mem_support_bind_iff]
    exact ⟨r,hr,hv⟩
  have old : cache (v.2,τ.2) a = cache τ a := by
    have unchanged (b : BbsDate.Addresses) (eq : a = embed b) := BbsDate.Repeated.outside p
      (p.wallet_cache w _ pair) b (fun sc => no (eq.symm ▸ C.embedded p b sc))
    rcases a with t|⟨j,t⟩
    · exact unchanged (0,t) rfl
    · fin_cases j
      · exact unchanged (1,t) rfl
      · rfl
  dsimp only at out
  unfold finish at out
  split at out
  · rw [support_pure,Set.mem_singleton_iff] at out
    subst z
    exact old
  next o pos =>
    unfold pmAt at out
    split at out
    · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at out
      obtain ⟨b,hb,rfl⟩ := out
      rcases a with t|⟨j,t⟩
      · exact old
      · fin_cases j
        · exact old
        · apply (readPm _ _ hb).2.2 t
          intro eq
          apply no
          obtain ⟨cs,d,n⟩ := C.launch_fields p w r τ.1 hv pos
          refine ⟨p.actual w r,C.nym p (opened w r),
            C.firstPm o (C.nym p (opened w r)) m,?_⟩
          unfold address pmStatement at eq
          rw [cs,d,n] at eq
          exact eq
    · rw [support_pure,Set.mem_singleton_iff] at out
      subst z
      exact old

end DeviceBinding.BbsDatePm.Config

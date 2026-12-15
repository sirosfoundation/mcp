-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDatePrior

/-! # Table consistency for an adaptive BBS and DATE observer

Both arms keep all earlier entries, and can write only two in-scope
keys. This holds even when the response becomes an abort. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
local notation "Trial" => Result L N Msg

theorem stationary (σ : Table) : p.ExtendsByTwo σ σ :=
  p.unchanged σ (⟨0,[]⟩,0)

theorem run_cache (σ : Table) {z : Trial} (h : z ∈ support (p.run w σ)) :
    p.ExtendsByTwo σ z.2 := by
  classical
  simp only [run,mem_support_bind_iff] at h
  obtain ⟨u,_,t,_,h⟩ := h
  by_cases nz : u.1.1 ≠ 0 ∧ u.1.2 ≠ 0
  · let r : Nonzero BLSScalar × Nonzero BLSScalar := (⟨u.1.1,nz.1⟩,⟨u.1.2,nz.2⟩)
    let a := first p.stmt w r u.2
    simp only [play,dite_eq_left nz,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨⟨b,t₁⟩,hb,⟨d,t₂⟩,hd,rfl⟩ := h
    obtain ⟨_,hbc,hbu⟩ := Prepared.readCell _ _ hb
    obtain ⟨_,hdc,hdu⟩ := Prepared.readCell _ _ hd
    exact ⟨fun j v hv => hdc j v (hbc j v hv),
      p.scalarKey a,p.dateAddress w t,⟨_,p.scalarNames a⟩,⟨_,p.dateNames w t⟩,
      fun j hn hm => (hdu _ hm).trans (hbu _ hn)⟩
  · simp only [play,dite_eq_right nz,support_pure,Set.mem_singleton_iff] at h
    subst z
    exact p.stationary σ

theorem wallet_cache (σ : Table) {z : Trial} (h : z ∈ support (p.wallet w σ)) :
    p.ExtendsByTwo σ z.2 := by
  classical
  rw [wallet,mem_support_bind_iff] at h
  obtain ⟨r,_,hz⟩ := h
  unfold launch at hz
  split at hz
  · exact (p.install (p.actual w r)).run_cache _ σ hz
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact p.stationary σ

theorem public_cache (t : IssuerSample BlsG1) (σ : Table)
    {z : Trial} (h : z ∈ support (p.publicWallet t σ)) : p.ExtendsByTwo σ z.2 := by
  classical
  rw [publicWallet,mem_support_bind_iff] at h
  obtain ⟨v,_,hz⟩ := h
  unfold launchSim at hz
  split at hz
  · exact (p.install v).simulated_cache σ t hz
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact p.stationary σ

end DeviceBinding.BbsDate.Config.Single

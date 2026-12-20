-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowSingle
import Socket.Credential.ExposureService

/-! Size of the table after an actual rebuilt BBS, DATE and PM attempt, including the verifier replay. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N U k : ℕ} {Msg GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    [DecidableEq GT] (C : BbsDatePm.Config L N k Msg) (p : C.toConfig.Single U)
    (w : Witness BLSScalar BlsG1 U N)
    (d : BbsDate.Config.Single.Recipe N) (count : 1 ≤ k) (direct : Bool)
    (reg : ∀ v, (p.install v).Registered) (x : BLSScalar)
    (ok : p.Eligible w x) (seed : C.ValidSeed p w) (τ : State)
local notation "B" => BbsDatePm.setting (C.ports e) C.check

include reg ok seed in
theorem rebuiltSize {n : ℕ} (size : CacheSize (cache τ) n)
    {z} (hz : z ∈ support (recorded B (bbs C p w d count direct τ))) :
    CacheSize z.2.2 (n+3) := by
  rw [recorded_law _ (cache τ) _ (fun y hy => bbs_replay e C p w d count direct reg x
    ok seed τ hy),support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [TripleReplay.bbs,support_map] at hy
  obtain ⟨v,hv,rfl⟩ := hy
  change CacheSize (cache v.2) (n+3)
  rw [C.splitPrepared] at hv
  simp only [mem_support_bind_iff] at hv
  obtain ⟨u,hu,m,_,hz⟩ := hv
  simp only [BbsDatePm.Config.prepared,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hu
  obtain ⟨r,hr,l,hl,rfl⟩ := hu
  let q := p.route d (p.actual w r)
  have pair : l ∈ support (q.wallet w τ.1) := by
    rw [BbsDate.Config.Single.wallet,mem_support_bind_iff]
    exact ⟨r,hr,hl⟩
  exact C.finish_growth q (BbsDate.Config.Single.opened w r) τ (q.wallet_cache w _ pair) m hz n size

section
variable (params : Parameters) (M : Record) (a : BlsG1) (c : BLSScalar)
theorem growth (ok : ∀ i, Ready params i M a c) :
    Exposure.Growth (Exposure.serve (attempt e params M a c)) 3 := by
  apply Exposure.grow
  intro i t n sz z hz
  have small : CacheSize (cache (splitCache t)) n := by rwa [cache_split]
  exact rebuiltSize e (left params i) (template params i M) (DatePm.Ordered.witness params i M a c)
    (recipe params (M 0) (visibleNym params M)) (by decide) false (TripleProfile.layout params i M)
    params.x (ok i).credential (ok i).seed _ small hz
end
end DeviceBinding.BbsShows

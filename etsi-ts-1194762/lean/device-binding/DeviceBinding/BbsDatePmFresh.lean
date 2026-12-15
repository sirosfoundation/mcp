-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmNames

/-! # Fixed-preparation privacy for all three typed addresses

First read the exact two-slot transcript. Its native statement fixes
the PM nonce, digest and all shared commitment points. -/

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

theorem launch_fields (r : Coins₂) (σ : Table) {z : Result L N Msg}
    (h : z ∈ support (p.launch w σ r)) {o : PairView} (present : z.1 = some o) :
    o.1.statement.fields.commitments = p.actual w r ∧ o.1.digest = p.digest ∧
    (C.toConfig.dateView o.1).nonce = p.ds.nonce := by
  classical
  unfold launch at h
  split at h
  · simp only [BbsDate.Config.Single.run,mem_support_bind_iff] at h
    obtain ⟨u,_,t,_,h⟩ := h
    unfold play at h
    split at h
    · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
      obtain ⟨_,_,_,_,rfl⟩ := h
      dsimp only at present
      split at present
      · cases present
        exact ⟨rfl,rfl,rfl⟩
      · contradiction
    · obtain rfl := (Set.mem_singleton_iff.mp (by simpa only [support_pure] using h))
      contradiction
  · rw [support_pure,Set.mem_singleton_iff] at h
    subst z
    contradiction


noncomputable def launchAll (τ : State) (r : Coins₂) : ProbComp Result₃ := do
  let z ← p.launch w τ.1 r
  let m ← C.sampler h direct
  C.finish p (opened w r) τ.2 z m

theorem unroll (τ : State) :
    C.attempt p w (C.sampler h direct) τ = ($ᵗ Coins₂) >>= C.launchAll p w h direct τ := by
  simp only [attempt,prefixRun,bind_assoc,pure_bind]
  rfl

theorem after_pair (seed : C.ValidSeed p w) (τ : State) (r : Coins₂)
    (clear : C.Clear p τ (p.actual w r)) :
    C.launchAll p w h direct τ r =ᵈ
      (p.launch w τ.1 r >>= C.attach h direct (C.nym p w) τ.2) := by
  unfold launchAll
  apply EvalDistEq.bind_congr_of_support
  intro z hz
  have sw : C.ValidSeed p (opened w r) :=
    ⟨seed.count,seed.op,seed.bp,seed.nz,seed.diff,seed.nonzero⟩
  refine C.attach_law p (opened w r) h direct sw τ.2 z ?_
  intro o ho
  obtain ⟨eq,d,n⟩ := C.launch_fields p w r τ.1 hz ho
  refine ⟨C.launch_aligned p w r τ.1 hz ho,fun m => ?_⟩
  apply C.pmClear p clear
  refine ⟨C.nym p (opened w r),C.firstPm o (C.nym p (opened w r)) m,?_⟩
  unfold address pmStatement
  rw [eq,d,n]

noncomputable def simPrepared (aux : IssuerSample BlsG1) (ny : BlsG1)
    (τ : State) (v : Points N) : ProbComp Result₃ :=
  p.launchSim aux τ.1 v >>= C.attach h direct ny τ.2

theorem fresh (x : BLSScalar) (ok : p.Eligible w x) (seed : C.ValidSeed p w)
    (aux : IssuerSample BlsG1) (ha : aux.Valid x) (τ : State) (r : Coins₂)
    (clear : C.Clear p τ (p.actual w r)) :
    C.launchAll p w h direct τ r =ᵈ
      C.simPrepared p h direct aux (C.nym p w) τ (p.actual w r) :=
  (C.after_pair p w h direct seed τ r clear).trans
    ((p.uncached w x ok aux ha τ.1 r (C.pairClear p clear)).bind_left _)

end DeviceBinding.BbsDatePm.Config

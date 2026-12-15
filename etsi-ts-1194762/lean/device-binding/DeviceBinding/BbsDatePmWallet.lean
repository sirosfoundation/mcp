-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmRecheck

/-! # An honest BBS, DATE and PM attempt with one shared preparation

Count the complete prefix before drawing the extra PM mask. The
initial cache may be arbitrary for the pointwise verification result. -/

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


def finish (τ : PMTable) (z : Result L N Msg) (m : Mask) : ProbComp Result₃ :=
  match z.1 with
  | none => pure (none,(z.2,τ))
  | some o => C.pmAt p w o m (z.2,τ)

noncomputable def prefixRun (σ : Table) :
    ProbComp (Coins₂ × Result L N Msg) := do
  let r ← $ᵗ Coins₂
  let z ← p.launch w σ r
  pure (r,z)

theorem forget (σ : Table) :
    Prod.snd <$> prefixRun C p w σ = p.wallet w σ := by
  simp only [prefixRun,map_bind,map_pure,bind_pure,BbsDate.Config.Single.wallet]

noncomputable def attempt (masks : ProbComp Mask) (τ : State) : ProbComp Result₃ := do
  let u ← prefixRun C p w τ.1
  let m ← masks
  C.finish p (opened w u.1) τ.2 u.2 m

variable (reg : ∀ v, (p.install v).Registered) (x : BLSScalar) (ok : p.Eligible w x)
    (seed : C.ValidSeed p w)
include reg ok seed

theorem finish_ok (τ : State) {u : Coins₂ × Result L N Msg}
    (hu : u ∈ support (prefixRun C p w τ.1)) (m : Mask) {z : Result₃}
    (hz : z ∈ support (C.finish p (opened w u.1) τ.2 u.2 m)) :
    (∀ i a, cache τ i = some a → cache z.2 i = some a) ∧
    (C.Verified e z ↔ u.2.1 ≠ none ∧ C.keep m = true) ∧
    (z.1 ≠ none → C.Verified e z) := by
  simp only [prefixRun,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hu
  obtain ⟨r,hr,v,hv,rfl⟩ := hu
  have hw : v ∈ support (p.wallet w τ.1) := by
    rw [BbsDate.Config.Single.wallet,mem_support_bind_iff]
    exact ⟨r,hr,hv⟩
  obtain ⟨past,valid⟩ := p.wallet_ok w e reg x ok _ hw
  have prior := preserves τ (v.2,τ.2) past (fun _ _ h => h)
  dsimp only at hz ⊢
  cases h : v.1 with
  | none =>
    simp only [finish,h,support_pure,Set.mem_singleton_iff] at hz
    subst z
    refine ⟨prior,?_,fun no => (no rfl).elim⟩
    simp [Verified]
  | some o =>
    simp only [finish,h] at hz
    obtain ⟨a,ha,pass,reads⟩ := valid (by simp [h])
    cases Option.some.inj (h.symm.trans ha)
    have al := C.launch_aligned p w r τ.1 hv h
    have sw : C.ValidSeed p (opened w r) := ⟨seed.count,seed.op,seed.bp,seed.nz,seed.diff,seed.nonzero⟩
    obtain ⟨next,accept,reject⟩ :=
      C.step_ok p (opened w r) e o m (v.2,τ.2) sw al pass reads hz
    have required : z.1 ≠ none → C.keep m = true :=
      fun shown => Classical.byContradiction fun bad => shown (congrArg Prod.fst (reject bad))
    refine ⟨fun i a eq => next i a (prior i a eq),⟨?_,fun both => accept both.2⟩,
      fun seen => accept (required seen)⟩
    rintro ⟨b,hb,_⟩
    exact ⟨by simp,required (by simp [hb])⟩

end DeviceBinding.BbsDatePm.Config

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmPrivacy
import DeviceBinding.BbsDatePmGrowth

/-! # Public cache simulation preserves every earlier answer

On a guarded hit the simulator retains the entire prior table. On
any other reachable public output there is a real wallet execution
with that exact packet or abort and that entire final table. -/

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
local notation "Full" => Cache Addresses FieldWord
open Credential.Session

variable (x : BLSScalar) (ok : p.Eligible w x) (seed : C.ValidSeed p w)
  (aux : IssuerSample BlsG1) (ha : aux.Valid x) (τ : State)
include ok seed ha

theorem simulator_support {z : Result₃}
    (hz : z ∈ support (C.simulator p h direct aux (C.nym p w) τ)) :
    z = (none,τ) ∨ z ∈ support (C.attempt p w (C.sampler h direct) τ) := by
  have E := (p.commitment_hiding w).symm.bind_left
    (C.guarded p h direct aux (C.nym p w) τ)
  rw [simulator,support_eq_of_evalDistEq E,bind_map_left,mem_support_bind_iff] at hz
  obtain ⟨r,hr,hz⟩ := hz
  unfold guarded at hz
  split at hz
  next clear =>
    right
    rw [C.unroll p w h direct,mem_support_bind_iff]
    refine ⟨r,hr,?_⟩
    rwa [support_eq_of_evalDistEq (C.fresh p w h direct x ok seed aux ha τ r clear)]
  next =>
    rw [support_pure,Set.mem_singleton_iff] at hz
    exact Or.inl hz

theorem simulator_growth {z : Result₃}
    (hz : z ∈ support (C.simulator p h direct aux (C.nym p w) τ))
    (n : ℕ) (size : CacheSize (cache τ) n) :
    CacheSize (cache z.2) (n+3) := by
  rcases C.simulator_support p w h direct x ok seed aux ha τ hz with rfl|real
  · obtain ⟨s,len,all⟩ := size
    exact ⟨s,by omega,all⟩
  · exact C.real_growth p w τ _ real n size

theorem simulator_ok (reg : ∀ v, (p.install v).Registered) {z : Result₃}
    (hz : z ∈ support (C.simulator p h direct aux (C.nym p w) τ)) :
    (∀ i a, cache τ i = some a → cache z.2 i = some a) ∧
    (z.1 ≠ none → C.Verified e z) := by
  rcases C.simulator_support p w h direct x ok seed aux ha τ hz with rfl|real
  · exact ⟨fun _ _ h => h,fun no => (no rfl).elim⟩
  · exact C.wallet_ok p w e reg x ok seed _ τ real

end DeviceBinding.BbsDatePm.Config

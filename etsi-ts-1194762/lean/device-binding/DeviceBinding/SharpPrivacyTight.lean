-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyOneRow
import DeviceBinding.SharpPrivacyFixture

/-! A one-row example attaining the cubic order for this public
simulator. One digit, fixed nonce, arbitrary stored answer. Keep
the issuer refusal and the holder identity check. The selected
commitment is nonzero already. This is not a two-wallet lower bound. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Trial Table Setup Admissible)

namespace OneDigit

variable (p : Parameters) (scope : ScalarPluginContext)
    (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)
local notation "D" => request scope

variable (c a b : BlsG1) (word : FieldWord) [DecidableEq Address]

local notation "T" => initial p scope n hash c a b word

variable {Raw : Type} (x : BLSScalar) (policy : Honest.Policy Raw)
    (m : Raw) (pk : BlsG1) (h v : BLSScalar)

local notation "View" => view (Raw := Raw) p D hash x
local notation "Actual" => Honest.trial p D hash cyclic x policy m pk h (pure n) T
local notation "Event" => Exact.contact p D hash T

theorem raw_mass (nz : c ≠ 0) (setup : Setup p x)
    (ok : Admissible p D policy m pk h v) :
    Pr{let z ← Actual}[Event (View z)] =
      (1 - Honest.fee)^2 / (blsOrder : ℝ≥0∞)^3 := by
  rw [← prEvent_map,trial_eq,map_bind]
  refine (factor _ _ (fun e => Honest.issue p x policy m pk e = none)
    _ ((1 - Honest.fee) * ((blsOrder : ℝ≥0∞)^3)⁻¹) ?_ ?_).trans ?_
  · intro e hs
    obtain ⟨entry,issued⟩ := Option.ne_none_iff_exists'.mp hs
    have ready := (Honest.ready_of_issue p D x policy m pk h v setup ok e issued).2
    rw [attempt,issued,after_eq,joined,pure_bind,Exact.contact_mass]
    exact hit_exact p scope n hash cyclic _ c a b word nz setup.holderBase ready.upper
  · intro e hs
    rw [attempt,hs,map_pure,prEvent_eq_zero_iff]
    intro z hz
    rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact id
  · rw [Honest.issue_loss p D x policy m pk h v setup ok,div_eq_mul_inv,pow_two,mul_assoc]

theorem raw_distance (nz : c ≠ 0) (setup : Setup p x)
    (ok : Admissible p D policy m pk h v) :
    tv (View <$> Actual) (publicAfter p D hash cyclic (pure n) T) =
      (1 - Honest.fee)^2 / (blsOrder : ℝ≥0∞)^3 :=
  (Exact.exact_trial p D hash cyclic x policy m pk h v (pure n) T setup ok).trans
    (raw_mass p scope n hash cyclic c a b word x policy m pk h v nz setup ok)

open Sampled
open Honest.Online (Registration)

def fixed : Scope :=
  ⟨fun _ => D,hash,fun _ => pure n,fun u => initial u scope n hash c a b word⟩

local notation "S" => fixed scope n hash c a b word

theorem one_limit :
    limited S 1 p := by
  refine ⟨fun _ => {row p scope n hash c a b},?_,fun _ _ => by simp⟩
  intro u hu
  change u ∈ support (pure n : ProbComp PluginNonce) at hu
  rw [support_pure,Set.mem_singleton_iff] at hu
  subst u
  exact covers p scope n hash c a b word

theorem sampled_distance (R : Registration Raw) (i : Inputs Raw)
    (nz : c ≠ 0) (ok : ∀ q, R.Installed q → good S R i q) :
    tv (real S R i) (simulated S R) =
      (1 - Honest.fee)^2 / (blsOrder : ℝ≥0∞)^3 := by
  rw [(Exact.one_show S R i ok).exact_tv,real_law,prEvent_bind_eq_tsum]
  have atKey (k : BLSScalarˣ) :
      Pr{let z ← realAt S R i k}[Exact.detected S z] =
        (1 - Honest.fee)^2 / (blsOrder : ℝ≥0∞)^3 := by
    let q := R.parameters k
    obtain ⟨u,hu⟩ := ok q (R.installed k)
    rw [realAt,prEvent_map]
    exact raw_mass q scope n hash R.cyclic c a b word k (R.policy q)
      (i.raw q) (i.point q) (i.holder q) u nz (R.setup k) hu
  simp_rw [atKey]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

/-- A concrete supported plan for the one-digit interval. The
deliberately related generators serve only as a functional example. -/
theorem fixture_distance (basis : Fixture.Basis) (nz : c ≠ 0) :
    let R := PairTest.registration basis
    tv (real S R (PairTest.first basis)) (simulated S R) =
      (1 - Honest.fee)^2 / (blsOrder : ℝ≥0∞)^3 := by
  refine sampled_distance scope n hash c a b word _ _ nz (fun q hq => ?_)
  have old := (PairTest.both basis q hq).1
  exact ⟨1,old.admits,old.encode,old.holder,old.point,old.numerator,old.lower,
    (by decide : (1 : BLSScalar).val ≤ 1)⟩

end OneDigit

end DeviceBinding.SharpDate.Privacy

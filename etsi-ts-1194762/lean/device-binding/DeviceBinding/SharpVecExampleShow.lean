-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecExampleCoins
import DeviceBinding.SharpVecRegisteredShow

/-! A sampled issuer, both attempted signings and either wallet in
the five-coordinate fixture. The observation retains the public audit
count and completion bit. No recovered sibling data is disclosed.
The prior table and nonce law may depend on the public installation. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online Online.Common OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis) (hash : Digest 5 2 2)
    (nonce : Config 5 2 2 → ProbComp PluginNonce) (prior : Config 5 2 2 → Table 5 2 2)
    [DecidableEq (Address 5 2 2)] (side : Bool)
local notation "R" => registration b
local notation "I" => (fun _ : Config 5 2 2 => holder b false)
local notation "J" => (fun _ : Config 5 2 2 => holder b true)
local notation "T" => seen R hash I J nonce prior

theorem on_path {z : View 5 2 2 BLSScalar × ℕ × Bool} (hz : z ∈ support (T side)) :
    ∃ k ∈ support keys, let p := (R).parameters k
      z.1 ∈ support (real p hash (R).cyclic k policy (holder b false) (holder b true)
        (nonce p) (prior p) side) := by
  have E := seen_project R hash I J nonce prior side
  have h : z.1 ∈ support (Prod.fst <$> T side) := by
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  rw [support_eq_of_evalDistEq E,mem_support_bind_iff] at h
  exact h

theorem observed_rows {z : View 5 2 2 BLSScalar × ℕ × Bool}
    (hz : z ∈ support (T side)) (test : Privacy.Full 5 2 2 → Prop)
    (reached : ReachedWith test z.1) : TwoRows b z.1 := by
  obtain ⟨k,_,hk⟩ := on_path b hash nonce prior side hz
  exact actual_rows b k hash _ _ side test hk reached

theorem sampled_replies (a c : Bool) :
    Pr{let z ← T side}[flags z.1 = (a,c)] = chance a * chance c := by
  have E := (seen_project R hash I J nonce prior side).prEvent_eq (fun z => flags z = (a,c))
  rw [prEvent_map,prEvent_bind_eq_tsum] at E
  have each (k : BLSScalarˣ) := (outcomes b k hash (nonce ((R).parameters k))
    (prior ((R).parameters k)) false true side a c).1
  rw [E]
  conv_rhs => rw [← one_mul (chance a * chance c),← tsum_prEvent_eq_one keys,← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  exact congrArg (HMul.hMul _) (each k)

theorem sampled_rates :
    Pr{let z ← T side}[TwoRows b z.1 ∧ ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
    Pr{let z ← T side}[TwoRows b z.1 ∧ ReachedWith Passed z.1] = (1 - fee) ^ 5 := by
  obtain ⟨reach,pass⟩ := seen_rates R hash I J nonce prior
    (admitted b false) (admitted b true) side
  have eq (test : Privacy.Full 5 2 2 → Prop) :
      Pr{let z ← T side}[TwoRows b z.1 ∧ ReachedWith test z.1] =
      Pr{let z ← T side}[ReachedWith test z.1] :=
    prEvent_congr_of_support _ _ _ (fun z hz =>
      and_iff_right_of_imp (observed_rows b hash nonce prior side hz test))
  rw [eq,eq]
  exact ⟨reach,pass⟩

theorem witnessed :
    Pr{let k ← keys}[Available b k] = 1 ∧
    T false =ᵈ T true ∧
      ∀ which, ∃ z ∈ support (T which), TwoRows b z.1 ∧ ReachedWith Passed z.1 := by
  refine ⟨mass b,seen_choice R hash I J nonce prior (admitted b false) (admitted b true)
    (fun p hp => (permitted b p hp).2.2),fun which => ?_⟩
  refine (prEvent_pos_iff (T which) (fun z => TwoRows b z.1 ∧ ReachedWith Passed z.1)).mp ?_
  rw [(sampled_rates b hash nonce prior which).2]
  exact positive _

end DeviceBinding.SharpVec.Honest.Example

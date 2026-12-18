-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecReplayAttribution
import DeviceBinding.SharpVecExampleShow
import DeviceBinding.SharpReplayRational

/-! A complete replay on the five-coordinate registration, with both
signing requests, the wallet guard, and the sampled issuer left in the law.
The initial logical table is empty. The private sibling data are only
witnesses to the interpretation of the visible success bit. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online Online.Common OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
open SharpDate.Honest.Online.Common (gated_rate)
open SharpDate.Replay.HonestRun (hitRate hitRate_pos)
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem fixed_rate {A B : Type} (src : ProbComp A) (next : A → ProbComp B)
    (test : B → Prop) (value : ℝ≥0∞)
    (law : ∀ a, Pr{let z ← next a}[test z] = value) :
    Pr{let z ← src >>= next}[test z] = value := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

variable (b : SharpDate.Fixture.Basis) (hash : Digest 5 2 2)
    (nonce : Config 5 2 2 → ProbComp PluginNonce) [DecidableEq (Address 5 2 2)]
    (side : Bool)
local notation "R" => registration b
local notation "I" => holder b false
local notation "J" => holder b true
local notation "E" => (fun _ : Address 5 2 2 => (none : Option FieldWord))

section Fixture
variable (k : BLSScalarˣ)
local notation "P" => Registration.parameters (registration b) k
local notation "T" => auditReal P hash (Registration.cyclic (registration b)) k policy I J (nonce P) E side

theorem replay_rate :
    Pr{let z ← T}[z.2.1.bind Prod.snd ≠ none] = (1 - fee) ^ 5 * hitRate := by
  have setupK := (R).setup k
  have left : Cleared P policy I := admitted b false _ ((R).installed k)
  have right : Cleared P policy J := admitted b true _ ((R).installed k)
  rw [auditReal_law P hash (R).cyclic k policy I J (nonce P) E side]
  conv_rhs => rw [show (1 - fee) ^ 5 = (1 - fee) * ((1 - fee) * (1 - fee) ^ 3) by
    rw [← pow_succ',← pow_succ'],mul_assoc,mul_assoc]
  refine after_signing P k policy I setupK left _ _ _ ?_ ?_
  · intro e a ha
    refine after_signing P k policy J setupK right _ _ _ ?_ ?_
    · intro f c hc
      obtain ⟨_,ui,wi⟩ := row_ready P k policy setupK I left e ha
      obtain ⟨_,uj,wj⟩ := row_ready P k policy setupK J right f hc
      rw [audit_issued P hash (R).cyclic k policy I J (nonce P) E side e f a c ha hc ui uj]
      apply fixed_rate
      intro n
      rw [prEvent_map]
      let w := choose (signedRow I a) (signedRow J c) side
      have readyK : Ready P w k := by cases side <;> [exact wi; exact wj]
      change Pr{let z ← audited P n hash (R).cyclic w E}[z.2.1.bind Prod.snd ≠ none] = _
      refine (gated_rate (draws P) (auditAt P n hash (R).cyclic w E)
        (fun r => keep P w r.t r.rho = true) _ hitRate ?_ ?_).trans ?_
      · intro r hr
        simpa [hr] using
          (auditAt_rates P n hash (R).cyclic w E k readyK r).1
      · intro r hr
        simpa [hr] using
          (auditAt_rates P n hash (R).cyclic w E k readyK r).1
      · rw [guard_exact P (R).cyclic w setupK.holderBase]
    · intro f hf
      rw [audit_refused P hash (R).cyclic k policy I J (nonce P) E side e f (.inr hf)]
      simp
  · intro e he
    apply fixed_rate
    intro f
    rw [audit_refused P hash (R).cyclic k policy I J (nonce P) E side e f (.inl he)]
    simp

theorem attribution_rate :
    Pr{let z ← T}[Attributed P hash k policy I J (nonce P) E side z] =
      (1 - fee) ^ 5 * hitRate := by
  rw [← replay_rate b hash nonce side k]
  exact prEvent_congr_of_support _ _ _ fun _ hz =>
    (auditReal_attributed P hash (R).cyclic k policy I J (nonce P) E side ((R).setup k)
      (admitted b false _ ((R).installed k)) (admitted b true _ ((R).installed k)) hz).symm

end Fixture

end DeviceBinding.SharpVec.Honest.Example

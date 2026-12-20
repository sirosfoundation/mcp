-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecExample
import DeviceBinding.SharpVecClient

/-! Explicit successful coins and the full one-call distribution at
the same two registered records. The deterministic check allows any
total logical oracle. The probability includes refusals and aborts. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis) (side : Bool)
local notation "P" => config b
local notation "W" => walletCredential b side

def tape (t : SharpDate.Tape date) : Draw P :=
  ⟨⟨1,1,1,0,1⟩,fun _ => 1,t⟩

theorem kept (t : SharpDate.Tape date) :
    keep P W (tape b t).t (tape b t).rho = true := by
  apply decide_eq_true
  constructor
  · change (secret side + 1) • b.g ≠ 0
    exact smul_ne_zero (by cases side <;> decide) b.nz
  · intro j
    change (raw side (layout.pos j)) • ((2 : BLSScalar) • b.g) + (1 : BLSScalar) • b.g ≠ 0
    rw [← mul_smul,← add_smul]
    exact smul_ne_zero (by cases side <;> fin_cases j <;> decide) b.nz

theorem issued_accepted (n : PluginNonce) (hash : Digest 5 2 2)
    (t : SharpDate.Tape date) (H : Address 5 2 2 → FieldWord) :
    ∃ a, issue P 1 policy (raw side) (point b side) 0 = some a ∧
      Logged P 1 policy (raw side) (point b side) a ∧
      credential (secret side) a.input a.reply = W ∧
      verify P n hash H 1 (wallet P n hash b.cyclic W (tape b t) H) = true := by
  obtain ⟨a,yes,eq⟩ := obtained b side
  exact ⟨a,yes,(exact_entry _ _ _ _ _ _ yes).2,eq,
    complete _ _ _ _ _ _ _ _ (ready b side) (kept b side t)⟩

theorem positive (m : ℕ) : 0 < (1 - fee) ^ m := by
  apply pos_iff_ne_zero.mpr
  apply pow_ne_zero
  apply ne_of_gt
  rw [tsub_pos_iff_lt,fee,ENNReal.inv_lt_one]
  exact_mod_cast (by decide : 1 < blsOrder)

variable [DecidableEq (Address 5 2 2)] (hash : Digest 5 2 2) (nonce : ProbComp PluginNonce)
  (prior : Table 5 2 2)
local notation "C" => oneClient P policy hash b.cyclic (raw side) (point b side) (secret side) nonce prior
local notation "T" => challenge P 1 policy C

theorem actual :
    IsQueryBoundP ((C) P) (fun u => u.isRight = true) 1 ∧
    Pr{let z ← T}[Success P hash 1 policy (raw side) (point b side) (attach z)] =
      (1 - fee) ^ 4 ∧
    ∃ z ∈ support (T), Success P hash 1 policy (raw side) (point b side) (attach z) := by
  have E := client_success P 1 policy hash b.cyclic (raw side) (point b side) (secret side)
    nonce prior (setup b) (ok b side)
  refine ⟨one_budget _ _ _ _ _ _ _ _ _,E,(prEvent_pos_iff _ _).mp ?_⟩
  rw [E]
  exact positive _

end DeviceBinding.SharpVec.Honest.Example

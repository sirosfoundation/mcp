-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecExampleRows

/-! No key filtering in this fixture. At every installed key the
same explicit coin suffices to sign both records. On actual independent
draws both acceptance and refusal still have positive probability,
including a refusal on the first attempt followed by success. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online Online.Common OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis) (k : BLSScalarˣ)
local notation "R" => registration b
local notation "P" => Registration.parameters (registration b) k

def Available : Prop :=
  ∀ side, ∃ a : Entry 5 BLSScalar,
    issue P k policy (raw side) (point b side) 0 = some a ∧
    Logged P k policy (raw side) (point b side) a

theorem available : Available b k := by
  intro side
  have E := issue_iff P k policy (raw side) (point b side) (secret side) ((R).setup k)
    (admitted b side _ ((R).installed k)) 0
  obtain ⟨a,h⟩ := Option.ne_none_iff_exists'.mp (mt E.mp (by simp))
  exact ⟨a,h,(exact_entry _ _ _ _ _ _ h).2⟩

theorem mass : Pr{let x ← keys}[Available b x] = 1 :=
  prEvent_eq_one_of_forall_mem_support _ _ (fun x _ => available b x)

theorem chance_positive (a : Bool) : 0 < chance a := by
  cases a
  · change 0 < fee
    unfold fee
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · change 0 < 1 - fee
    simpa only [pow_one] using positive 1

variable (hash : Digest 5 2 2) (nonce : ProbComp PluginNonce)
    (prior : Table 5 2 2) [DecidableEq (Address 5 2 2)] (l r side : Bool)
local notation "I" => holder b l
local notation "J" => holder b r
local notation "T" => real P hash (Registration.cyclic (registration b)) k policy I J nonce prior side

theorem outcomes (a c : Bool) :
    Pr{let z ← T}[flags z = (a,c)] = chance a * chance c ∧
    ∃ z ∈ support (T), flags z = (a,c) ∧ z.1.calls.length = 2 ∧
      (a = false ∨ c = false → z.2 = none) := by
  have E := flags_rate P k policy I J hash ((R).cyclic) nonce prior side ((R).setup k)
    (admitted b l _ ((R).installed k)) (admitted b r _ ((R).installed k)) a c
  refine ⟨E,?_⟩
  have pos := ENNReal.mul_pos (chance_positive a).ne' (chance_positive c).ne'
  rw [← E] at pos
  obtain ⟨z,hz,hf⟩ := (prEvent_pos_iff _ _).mp pos
  obtain ⟨e,f,calls,rep,_,stop⟩ := two_attempts P k policy I J hash ((R).cyclic) nonce prior side hz
  refine ⟨z,hz,hf,by rw [calls]; rfl,fun miss => stop ?_⟩
  simp only [flags,rep,receipts,reply,entry,Holder.ask,Prod.mk.injEq] at hf
  rcases miss with h|h
  · left
    simpa [h] using hf.1
  · right
    simpa [h] using hf.2

end DeviceBinding.SharpVec.Honest.Example

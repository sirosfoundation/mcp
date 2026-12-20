-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecExampleLive
import DeviceBinding.SharpVecReplyRates
import DeviceBinding.SharpVecCommonPrivacy

/-! Identification of both actual log entries on a reached nonce.
The two inputs have equal disclosure, different values at each
remaining position and different public holder points. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online Online.Common OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis)
local notation "R" => registration b
local notation "I" => holder b false
local notation "J" => holder b true

theorem permitted (p : Config 5 2 2) (hp : (R).Installed p) :
    Cleared p ((R).policy p) I ∧ Cleared p ((R).policy p) J ∧
    Matched p ((R).policy p) I J := by
  refine ⟨admitted b false p hp,admitted b true p hp,?_⟩
  obtain ⟨k,_,rfl⟩ := ((R).installed_iff p).mp hp
  exact equal

def TwoRows (z : View 5 2 2 BLSScalar) : Prop :=
  ∃ a c : Entry 5 BLSScalar, z.1.log = [a,c] ∧ z.1.replies = (some a.reply,some c.reply) ∧
    z.1.calls = ledger I J a.reply.2 c.reply.2 ∧
    Logged z.1.params z.1.issuer policy (raw false) (point b false) a ∧
    Logged z.1.params z.1.issuer policy (raw true) (point b true) c ∧
    a.input.1 ≠ c.input.1 ∧ a.input.2 ∘ layout.rev = c.input.2 ∘ layout.rev ∧
    (∀ i, i.val ≥ 2 → a.input.2 i ≠ c.input.2 i)

variable (k : BLSScalarˣ) (hash : Digest 5 2 2) (nonce : ProbComp PluginNonce)
    (prior : Table 5 2 2) [DecidableEq (Address 5 2 2)] (side : Bool)
local notation "P" => Registration.parameters (registration b) k
local notation "T" => real P hash (Registration.cyclic (registration b)) k policy I J nonce prior side

theorem actual_rows (test : Privacy.Full 5 2 2 → Prop) {z : View 5 2 2 BLSScalar}
    (hz : z ∈ support (T)) (yes : ReachedWith test z) : TwoRows b z := by
  obtain ⟨e,f,calls,replies,log,stop⟩ :=
    two_attempts P k policy I J hash (Registration.cyclic (registration b)) nonce prior side hz
  have issuer : z.1.params = P ∧ z.1.issuer = k := by
    unfold Common.real at hz
    rw [support_map] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact ⟨rfl,rfl⟩
  have live : z.2 ≠ none := by
    intro h
    simp [ReachedWith,h] at yes
  obtain ⟨la,lc⟩ := not_or.mp (mt stop live)
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp la
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp lc
  have ea := exact_entry P k policy (I).raw (I).point e ha
  have ec := exact_entry P k policy (J).raw (J).point f hc
  have ia : a.input = (point b false,raw false) :=
    (ready_of_issue P k policy (I).raw (I).point (I).scalar ((R).setup k)
      (admitted b false _ ((R).installed k)) e ha).1
  have ic : c.input = (point b true,raw true) :=
    (ready_of_issue P k policy (J).raw (J).point (J).scalar ((R).setup k)
      (admitted b true _ ((R).installed k)) f hc).1
  refine ⟨a,c,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [log,ha,hc]
    rfl
  · rw [replies]
    simp only [receipts,reply,entry,Holder.ask,ha,hc,Option.map_some]
  · rw [ea.1,ec.1,calls]
  · rw [issuer.1,issuer.2]
    exact ea.2
  · rw [issuer.1,issuer.2]
    exact ec.2
  · rw [ia,ic]
    exact separate b
  · rw [ia,ic]
    exact equal
  · rw [ia,ic]
    exact distinct

end DeviceBinding.SharpVec.Honest.Example

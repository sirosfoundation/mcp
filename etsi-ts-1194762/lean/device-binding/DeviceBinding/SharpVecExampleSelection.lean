-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecExampleCases
import DeviceBinding.SharpVecFirstMatch

/-! The selected credential scans to its own row for both comparisons.
Selection is scored against the actual signed rows and the holder's
chosen credential, independently of whether replay completes. The
display exposes neither the choice nor the scan result. -/

namespace DeviceBinding.SharpVec.Honest.Example.Variation
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online Online.Common OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis) (v : Variation)
local notation "R" => registration b
local notation "I" => holder b false
local notation "J" => other b v

def Selects (side : Bool) (z : View 5 2 2 BLSScalar) : Prop :=
  ∃ a c : Entry 5 BLSScalar,
    z.1.log = [a,c] ∧ z.1.replies = (some a.reply,some c.reply) ∧
    z.1.calls = ledger I J a.reply.2 c.reply.2 ∧
    Difference v a.input c.input ∧ firstRow a c side = (if side then c else a) ∧
    Keyed.Record z.1.params z.1.issuer policy z.1.log (chosen I J a c side)
      (if side then c else a)

variable (k : BLSScalarˣ) (hash : Digest 5 2 2)
  (nonce : Config 5 2 2 → ProbComp PluginNonce) (prior : Config 5 2 2 → Table 5 2 2)
  [DecidableEq (Address 5 2 2)] (side : Bool)
local notation "P" => Registration.parameters (registration b) k
local notation "T" => real P hash (Registration.cyclic (registration b)) k policy I J (nonce P) (prior P) side

theorem fixed {z : View 5 2 2 BLSScalar} (hz : z ∈ support (T))
    (test : Privacy.Full 5 2 2 → Prop) (yes : ReachedWith test z) :
    Selects b v side z := by
  obtain ⟨e,f,calls,replies,log,stop⟩ :=
    two_attempts P k policy I J hash (R).cyclic _ _ side hz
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
  have l := admitted b false P ((R).installed k)
  have r := (allowed b v P ((R).installed k)).1
  have diff : Difference v a.input c.input := by
    rw [(ready_of_issue P k policy (I).raw (I).point (I).scalar ((R).setup k) l e ha).1,
        (ready_of_issue P k policy (J).raw (J).point (J).scalar ((R).setup k) r f hc).1]
    exact (inputs b v).1
  have scan := firstRow_selected a c side (different v diff)
  have rows : z.1.log = [a,c] := by rw [log,ha,hc]; rfl
  refine ⟨a,c,rows,?_,?_,diff,scan,?_⟩
  · rw [replies]
    simp only [receipts,reply,entry,Holder.ask,ha,hc,Option.map_some]
  · rw [ea.1,ec.1,calls]
  · rw [issuer.1,issuer.2,rows,← scan]
    exact firstRecord P k policy I J a c side l r ea.2 ec.2

local notation "L" => (fun _ : Config 5 2 2 => holder b false)
local notation "U" => (fun _ : Config 5 2 2 => other b v)
local notation "Trial" => seen R hash L U nonce prior

theorem resolved {z} (hz : z ∈ support (Trial side))
    (test : Privacy.Full 5 2 2 → Prop) (yes : ReachedWith test z.1) :
    Selects b v side z.1 := by
  have E := seen_project R hash L U nonce prior side
  have h : z.1 ∈ support (Prod.fst <$> Trial side) := by
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  rw [support_eq_of_evalDistEq E,mem_support_bind_iff] at h
  obtain ⟨key,_,hk⟩ := h
  exact fixed b v key hash nonce prior side hk test yes

theorem rates :
    Pr{let z ← Trial side}[Selects b v side z.1 ∧ ReachedWith (fun _ => True) z.1] =
      (1 - fee) ^ 2 ∧
    Pr{let z ← Trial side}[Selects b v side z.1 ∧ ReachedWith Passed z.1] =
      (1 - fee) ^ 5 := by
  obtain ⟨reach,pass⟩ := seen_rates R hash L U nonce prior
    (admitted b false) (fun p hp => (allowed b v p hp).1) side
  have eq (test : Privacy.Full 5 2 2 → Prop) :
      Pr{let z ← Trial side}[Selects b v side z.1 ∧ ReachedWith test z.1] =
      Pr{let z ← Trial side}[ReachedWith test z.1] :=
    prEvent_congr_of_support _ _ _ (fun z hz =>
      and_iff_right_of_imp (resolved b v hash nonce prior side hz test))
  rw [eq,eq]
  exact ⟨reach,pass⟩

theorem witnessed :
    Trial false =ᵈ Trial true ∧
    ∀ which, ∃ z ∈ support (Trial which), Selects b v which z.1 ∧ ReachedWith Passed z.1 := by
  refine ⟨seen_choice R hash L U nonce prior (admitted b false)
    (fun p hp => (allowed b v p hp).1) (fun p hp => (allowed b v p hp).2),fun which => ?_⟩
  refine (prEvent_pos_iff (Trial which) (fun z => Selects b v which z.1 ∧ ReachedWith Passed z.1)).mp ?_
  rw [(rates b v hash nonce prior which).2]
  exact positive _

end DeviceBinding.SharpVec.Honest.Example.Variation

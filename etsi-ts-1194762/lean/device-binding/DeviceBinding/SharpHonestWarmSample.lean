-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWarm

/-! Accounting for the actual pre-nonce service calls, the one-cell
cache and all signing failures. The old nonce is fixed independently
of the issuer draw. No public client sees the signing coin or the log. -/

namespace DeviceBinding.SharpDate.Honest.Online.Warm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32)
local notation "A" => Privacy.Row.cell b hash m
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request
local notation "C" => ask b hash m

variable [DecidableEq Address]
local notation "T" => Privacy.Row.initial b hash m

theorem exactly_one (word : FieldWord) :
    CacheSize (T word) 1 ∧ ¬ CacheSize (T word) 0 := by
  refine ⟨Privacy.Row.size b hash m word,?_⟩
  rintro ⟨l,len,covered⟩
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
  have old := covered A ((Privacy.Row.single b hash m word A).mpr rfl)
  rw [empty] at old
  exact List.not_mem_nil old

theorem attempted (p : Parameters) (x : BLSScalar) (policy : Policy ℕ)
    {z} (hz : z ∈ support (attempts p x policy C)) :
    z.2.2.length = 1 ∧ CacheSize z.2.1 1 ∧ ¬ CacheSize z.2.1 0 ∧
    ∃ word e, z.2.2 = [((b.g,1),e)] ∧ z.2.1 = T word ∧ z.2.1 A = some word ∧
      z.1 = (issue p x policy 1 b.g e).map Entry.reply ∧
      successful p x policy z.2.2 = (issue p x policy 1 b.g e).toList := by
  rw [attempts_law] at hz
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨word,_,e,_,rfl⟩ := hz
  refine ⟨rfl,(exactly_one b hash m word).1,(exactly_one b hash m word).2,
    word,e,rfl,rfl,Privacy.Row.present b hash m word,rfl,?_⟩
  cases h : issue p x policy 1 b.g e <;> simp [successful,entry,h]

local notation "Z" => Registration.beginRun (R) C

theorem sampled_law :
    Z = (do
      let k ← keys
      let p := (R).parameters k
      let word ← $ᵗ FieldWord
      let e ← $ᵗ BLSScalar
      let a := issue p k ((R).policy p) 1 b.g e
      pure (k,a.map Entry.reply,T word,a.toList)) := by
  simp only [Registration.beginRun,start_law,map_bind,map_pure]

theorem sampled_support {z} (hz : z ∈ support Z) :
    let p := (R).parameters z.1
    let l := (R).policy p
    ∃ word e, z.2.2.1 = T word ∧ z.2.2.1 A = some word ∧
      z.2.1 = (issue p z.1 l 1 b.g e).map Entry.reply ∧
      z.2.2.2 = (issue p z.1 l 1 b.g e).toList ∧
      (z.2.1 = none ↔ z.2.2.2 = []) ∧ (z.2.1 = none ↔ (z.1 : BLSScalar) + e = 0) := by
  rw [sampled_law] at hz
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨k,_,word,_,e,_,rfl⟩ := hz
  let p := (R).parameters k
  let l := (R).policy p
  refine ⟨word,e,rfl,Privacy.Row.present b hash m word,rfl,rfl,?_,?_⟩
  · simp
  · change (issue p k l 1 b.g e).map Entry.reply = none ↔ (k : BLSScalar) + e = 0
    rw [Option.map_eq_none_iff]
    exact Privacy.refusal_iff p D k l 1 b.g 1 1 ((R).setup k) (Branch.admitted b k) e

omit [DecidableEq Address] in
private theorem average {U V : Type} (draw : ProbComp U) (go : U → ProbComp V)
    (test : V → Prop) (rate : ℝ≥0∞)
    (law : ∀ u, Pr{let z ← go u}[test z] = rate) :
    Pr{let z ← draw >>= go}[test z] = rate := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

theorem sampled_refusal :
    Pr{let z ← Z}[z.2.1 = none] = fee := by
  rw [sampled_law]
  apply average
  intro k
  apply average
  intro word
  let p := (R).parameters k
  let l := (R).policy p
  rw [← map_eq_pure_bind,prEvent_map]
  refine Eq.trans ?_ (issue_loss p D k l 1 b.g 1 1 ((R).setup k) (Branch.admitted b k))
  exact prEvent_congr _ _ _ (fun _ => Option.map_eq_none_iff)

end DeviceBinding.SharpDate.Honest.Online.Warm

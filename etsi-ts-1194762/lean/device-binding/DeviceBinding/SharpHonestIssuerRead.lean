-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWarmSample

/-! A real DATE read after seeing the installed issuer parameters.
The logical address uses the public earlier nonce and the digest with
this issuer, before the signing attempt and before the new nonce. -/

namespace DeviceBinding.SharpDate.Honest.Online.IssuerRead
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request

def cell (p : Parameters) : Address :=
  Privacy.Row.cell b (fun _ => hash p) old

def ask : Client ℕ Branch.St := fun p =>
  Warm.ask b (fun _ => hash p) old p

local notation "C" => ask b hash old
local notation "A" => cell b hash old

theorem limits (p : Parameters) :
    IsQueryBoundP (C p) (· matches .inl (.inr _)) 1 ∧
    IsQueryBoundP (C p) (fun u => u.isRight = true) 1 ∧
    IsQueryBoundP (C p) (fun _ => True) 2 :=
  Warm.limits b (fun _ => hash p) old p

variable (t : Tape D) (fallback : Packet)

def strategy : Keyed.Sample.Strategy ℕ Branch.St Replay.Nonce32 :=
  Profile.install (Warm.rules hash) C (Branch.prover b hash t fallback)

theorem budgets : Keyed.Sample.Budgets (R) (strategy b hash old t fallback) 1 3 1 :=
  ⟨fun _ _ => Replay.nonce_inj,fun p _ => (limits b hash old p).1,
    (Branch.budgets b hash t fallback).phase,fun p _ => (limits b hash old p).2.1⟩

variable [DecidableEq Address] (p : Parameters) (x : BLSScalar) (policy : Policy ℕ)
local notation "Z" => Registration.beginRun (R) C

private theorem congruent {client other : Client ℕ Branch.St}
    (eq : client p = other p) :
    attempts p x policy client = attempts p x policy other := by
  unfold attempts
  rw [eq]

theorem attempted {z} (hz : z ∈ support (attempts p x policy C)) :
    z.2.2.length = 1 ∧ CacheSize z.2.1 1 ∧ ¬ CacheSize z.2.1 0 ∧
    ∃ word e, z.2.2 = [((b.g,1),e)] ∧
      z.2.1 = Privacy.Row.initial b (fun _ => hash p) old word ∧ z.2.1 (A p) = some word ∧
      z.1 = (issue p x policy 1 b.g e).map Entry.reply ∧
      successful p x policy z.2.2 = (issue p x policy 1 b.g e).toList := by
  rw [congruent p x policy (client := C) (other := Warm.ask b (fun _ => hash p) old) rfl] at hz
  exact Warm.attempted b (fun _ => hash p) old p x policy hz

theorem start_law :
    start p x policy C = (do
      let (_,cache) ← (roStep (A p)).run (fun _ => none)
      let e ← $ᵗ BLSScalar
      let a := issue p x policy 1 b.g e
      pure (a.map Entry.reply,cache,a.toList)) := by
  rw [cell,Warm.fresh]
  simp only [bind_assoc,pure_bind]
  rw [start,congruent p x policy (client := C) (other := Warm.ask b (fun _ => hash p) old) rfl,← start]
  exact Warm.start_law b (fun _ => hash p) old p x policy

theorem sampled_law :
    Z = (do
      let k ← keys
      let q := (R).parameters k
      let (_,cache) ← (roStep (A q)).run (fun _ => none)
      let e ← $ᵗ BLSScalar
      let a := issue q k ((R).policy q) 1 b.g e
      pure (k,a.map Entry.reply,cache,a.toList)) := by
  simp only [Registration.beginRun,start_law,map_bind,map_pure]

theorem sampled_words :
    Z = (do
      let k ← keys
      let q := (R).parameters k
      let word ← $ᵗ FieldWord
      let e ← $ᵗ BLSScalar
      let a := issue q k ((R).policy q) 1 b.g e
      pure (k,a.map Entry.reply,Privacy.Row.initial b (fun _ => hash q) old word,a.toList)) := by
  simp only [sampled_law,cell,Warm.fresh,bind_assoc,pure_bind]

theorem sampled_support {z} (hz : z ∈ support Z) :
    let q := (R).parameters z.1
    let l := (R).policy q
    ∃ word e, z.2.2.1 = Privacy.Row.initial b (fun _ => hash q) old word ∧
      z.2.2.1 (A q) = some word ∧
      z.2.1 = (issue q z.1 l 1 b.g e).map Entry.reply ∧
      z.2.2.2 = (issue q z.1 l 1 b.g e).toList ∧
      (z.2.1 = none ↔ z.2.2.2 = []) ∧ (z.2.1 = none ↔ (z.1 : BLSScalar) + e = 0) := by
  rw [sampled_words] at hz
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨k,_,word,_,e,_,rfl⟩ := hz
  let q := (R).parameters k
  let l := (R).policy q
  refine ⟨word,e,rfl,Privacy.Row.present b (fun _ => hash q) old word,rfl,rfl,by simp,?_⟩
  change (issue q k l 1 b.g e).map Entry.reply = none ↔ (k : BLSScalar) + e = 0
  rw [Option.map_eq_none_iff]
  exact Privacy.refusal_iff q D k l 1 b.g 1 1 ((R).setup k) (Branch.admitted b k) e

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
  rw [sampled_words]
  apply average
  intro k
  apply average
  intro word
  let p := (R).parameters k
  let l := (R).policy p
  rw [← map_eq_pure_bind,prEvent_map]
  refine Eq.trans ?_ (issue_loss p D k l 1 b.g 1 1 ((R).setup k) (Branch.admitted b k))
  exact prEvent_congr _ _ _ (fun _ => Option.map_eq_none_iff)

end DeviceBinding.SharpDate.Honest.Online.IssuerRead

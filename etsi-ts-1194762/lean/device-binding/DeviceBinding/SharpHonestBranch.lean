-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFixture
import DeviceBinding.SharpPrivacyIssue
import DeviceBinding.SharpReplayFixture

/-! A real single signing call for holder point g and raw 1.
For every sampled key and every non-refusing signing coin, the actual
reply and its exact successful log row support a fixed eligible
wallet tape. A separate refusal branch has no successful row. The
issuer key and log are used only for scoring these support claims. -/

namespace DeviceBinding.SharpDate.Honest.Online.Branch
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request

abbrev St := Option Signature

def ask : Client ℕ St := oneRequest 1 b.g

theorem limits (p : Parameters) :
    IsQueryBoundP (ask b p) (· matches .inl (.inr _)) 0 ∧
    IsQueryBoundP (ask b p) (fun u => u.isRight = true) 1 := by
  simp [ask,oneRequest]

/-- Public reply and fixed holder data only. -/
def wallet (σ : Signature) := credential 1 (b.g,1) σ

def draw (t : Tape D) : Draw D := ⟨Fixture.draws,1,t⟩

variable (k : BLSScalarˣ) (e : BLSScalar)
local notation "P" => Registration.parameters (R) k
local notation "L" => Registration.policy (R) (P)
local notation "Call" => issue (P) k (L) 1 b.g

theorem admitted : Admissible (P) D (L) 1 b.g 1 1 :=
  (Privacy.PairTest.both b (P) ((R).installed k)).1

theorem issuing (nz : (k : BLSScalar) + e ≠ 0) :
    ∃ a : Entry ℕ, Call e = some a := by
  apply Option.ne_none_iff_exists'.mp
  exact mt (Privacy.refusal_iff (P) D k (L) 1 b.g 1 1 ((R).setup k)
    (admitted b k) e).mp nz

theorem ready (t : Tape D) {a : Entry ℕ} (hit : Call e = some a) :
    a.raw = 1 ∧ a.input = (b.g,1) ∧ a.reply.2 = e ∧
    Logged (P) k (L) 1 b.g a ∧
    Eligible (P) D (wallet b a.reply) (draw t).t (draw t).rho k := by
  obtain ⟨exp,log⟩ := exact_entry (P) k (L) 1 b.g e hit
  obtain ⟨u,h⟩ := ready_of_issue (P) D k (L) 1 b.g 1 1 ((R).setup k) (admitted b k) e hit
  rw [u] at h
  exact ⟨log.2.2.1,u,exp,log,h.issued,h.issuer,h.holder,
    (Fixture.ready b).blind,Fixture.point b,h.lower,h.upper⟩

variable [DecidableEq Address]

local notation "Pre" => start (P) k (L) (ask b)

theorem start_law :
    Pre = (do
      let f ← $ᵗ BLSScalar
      let entry := Call f
      pure (entry.map Entry.reply,(fun _ => none),entry.toList)) := by
  simp only [start,attempts,ask,oneRequest,simulateQ_spec_query,phase,StateT.run,
    publicStep,bind_assoc,pure_bind,map_bind,map_pure]
  refine bind_congr fun f => ?_
  cases h : Call f <;> simp [reply,successful,entry,h]

theorem supported {a : Entry ℕ} (hit : Call e = some a) :
    (some a.reply,(fun _ => none),[a]) ∈ support Pre := by
  rw [start_law,mem_support_bind_iff]
  exact ⟨e,mem_support_uniformSample _,by simp [hit]⟩

theorem refusal :
    (none,(fun _ => none),[]) ∈ support Pre := by
  have stop := (Privacy.refusal_iff (P) D k (L) 1 b.g 1 1 ((R).setup k)
    (admitted b k) (-(k : BLSScalar))).mpr (add_neg_cancel _)
  rw [start_law,mem_support_bind_iff]
  exact ⟨-(k : BLSScalar),mem_support_uniformSample _,by simp [stop]⟩

theorem at_one :
    ∃ a : Entry ℕ, (some a.reply,(fun _ => none),[a]) ∈
      support (start ((R).parameters 1) 1 ((R).policy ((R).parameters 1)) (ask b)) ∧
      wallet b a.reply = Fixture.tag b ∧ a.raw = 1 ∧ a.input = (b.g,1) ∧ a.reply.2 = 1 := by
  obtain ⟨a,hit,w⟩ := (fixture_calls b).1
  obtain ⟨params,policy⟩ := Privacy.PairTest.unchanged_at_one b
  have same : issue ((R).parameters 1) 1 ((R).policy ((R).parameters 1)) 1 b.g 1 = some a := by
    rw [policy,params]
    exact hit
  obtain ⟨exp,log⟩ := exact_entry _ _ _ _ _ _ hit
  have inp := (ready_of_issue _ D 1 _ 1 b.g 1 1 (fixture_setup b)
    (fixture_admissible b) 1 hit).1
  rw [inp] at w
  exact ⟨a,supported b 1 1 same,w,log.2.2.1,inp,exp⟩

end DeviceBinding.SharpDate.Honest.Online.Branch

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileAfterContract
import DeviceBinding.SharpProfileApplication
import DeviceBinding.SharpHonestIssuerPrefix
import DeviceBinding.SharpPrivacyIssuerRead

/-! A DATE read derived from the sampled issuer point. The security
experiment may continue with a fallback after refusal. The honest
experiment stops. Only their pre-nonce marginals are equated. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace InstalledRow

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32) [DecidableEq Address]
local notation "R" => PairTest.registration b
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "F" => Warm.rules hash
local notation "Read" => IssuerRow.read b hash old
local notation "Prep" => IssuerRow.prepare b hash old
local notation "Init" => Prefix.scope F (fun _ => none)
local notation "Paid" => AfterKey.realView Draw Regs Read F
local notation "Sim" => AfterKey.publicView Draw Regs Read F
local notation "W" => AfterKey.runs Draw Regs Read F
local notation "D" => tv (Paid X) Sim
local notation "A" => (1 - Honest.fee)^3
local notation "π" => Replay.HonestRun.hitRate
local notation "Req" => IssuerRead.ask b hash old

theorem size (word : FieldWord) (_ : word ∈ support ($ᵗ FieldWord)) (u : Unit)
    (p : Parameters) (_ : (Regs u).Installed p) : CacheSize (Prep word p).2 1 :=
  Row.size b (fun _ => hash p) old word

theorem issuance :
    (Warm.project <$> W X =ᵈ (R).beginRun Req) ∧
    Pr{let z ← W X}[(Warm.project z).2.1 = none] = Honest.fee ∧
    ∀ z ∈ support (W X),
      let p := z.2.1.parameters z.2.2.1
      z.1.2 (IssuerRow.addr b hash old p) = some z.1.1 ∧
      CacheSize z.1.2 1 ∧ ¬ CacheSize z.1.2 0 := by
  have h := IssuerRead.prefix_marginal b hash old
  refine ⟨h,?_,?_⟩
  · have eq := h.prEvent_eq (fun z => z.2.1 = none)
    rw [prEvent_map] at eq
    exact eq.trans (IssuerRead.sampled_refusal b hash old)
  · intro z hz
    rw [AfterKey.runs,AfterKey.after,pure_bind,mem_support_bind_iff] at hz
    obtain ⟨k,_,step⟩ := hz
    rw [mem_support_bind_iff] at step
    obtain ⟨a,ha,shown⟩ := step
    rw [support_map] at shown
    obtain ⟨_,_,rfl⟩ := shown
    exact (Row.support_prior b (fun _ => hash ((R).parameters k)) old ha).2

theorem bounded (i : Inputs ℕ) (which : i = X ∨ i = Y) (t : ℕ) :
    tv (IssuerRow.embed <$> Paid i) (IssuerRow.simulated b hash old t) ≤ Row.nonceFee t := by
  have ok : admitted Regs Init i := by
    rcases which with rfl | rfl
    · exact (Example.covered b hash).1
    · exact (Example.covered b hash).2
  have eq : Paid i =ᵈ IssuerRow.real b hash old i :=
    AfterKey.real_law Draw Regs Read ($ᵗ FieldWord) Prep F i (IssuerRow.read_law b hash old) ok
  let : MeasurableSpace IssuerRow.Output := ⊤
  rw [tv,measureETVDist_congr (eq.map IssuerRow.embed) EvalDistEq.rfl]
  exact IssuerRow.issuer_read b hash old i which t

theorem installed (t : Tape Fixture.request) (fallback : Packet) (limit : Option ℕ) :
    AfterKey.Guarantees Draw Regs Read F X Y 1 Req (Branch.prover b hash t fallback) 1 3 1 limit ∧
    Sample.Setup.aliasMass (IssuerRead.strategy b hash old t fallback) Draw Regs 3 limit = 0 ∧
    (∀ p, IsQueryBoundP (Req p) (fun _ => True) 2) := by
  have ok := Example.covered b hash
  exact ⟨AfterKey.combine Draw Regs Read ($ᵗ FieldWord) Prep F X Y 1
    (IssuerRow.read_law b hash old) (size b hash old) ok.1 ok.2
    Req (Branch.prover b hash t fallback) 1 3 1 limit
    (fun _ => IssuerRead.budgets b hash old t fallback),
    PairTest.alias_zero _ Draw (fun _ => b) 3 limit,fun p => (IssuerRead.limits b hash old p).2.2⟩

end InstalledRow

end DeviceBinding.SharpDate.Profile

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplaySupport
import DeviceBinding.SharpReplayPrior

/-! A once-only pre-nonce computation. The continuation sees its
returned state and nonce. The cache is threaded by the oracle. The
private log is retained only for scoring, never sent to the reader.
The cost counts second-phase executions only. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential
open MeasureTheory Rewinding

variable (p : Parameters) (d : Request) (hash : Digest)
  {St Log N : Type} [DecidableEq Address] [SampleableType N]
  (start : ProbComp (St × Table × Log)) (encode : N → PluginNonce) (P : St → N → Prover)
  (q₂ : ℕ)

noncomputable def prefixOriginal : ProbComp (Log × N × Decor) := do
  let (st,σ,log) ← start
  let n ← $ᵗ N
  (fun z => (log,n,z)) <$> original p d (encode n) hash σ (P st n)

noncomputable def prefixTrial : ProbComp ((Log × N × Saved) × ℕ) := do
  let (st,σ,log) ← start
  let n ← $ᵗ N
  (fun r => ((log,n,r.1),r.2)) <$> trial p d (encode n) hash σ (P st n) q₂

local notation "PT" => prefixTrial p d hash start encode P q₂
local notation "PO" => prefixOriginal p d hash start encode P

def project (r : (Log × N × Saved) × ℕ) : Log × N × Decor :=
  (r.1.1,r.1.2.1,r.1.2.2.1)

theorem prefix_law
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂) :
    project <$> PT =ᵈ PO := by
  simp only [prefixOriginal,prefixTrial,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  have law := (original_law p d (encode n) hash σ (P st n) q₂ (bound st n)).map
    (fun z => (log,n,z))
  rw [Functor.map_map] at law
  exact law

theorem prefix_supported {r} (mem : r ∈ support PT) {s} (got : r.1.2.2.2 = some s) :
    Native p d (encode r.1.2.1) hash r.1.2.2.1.1 s := by
  simp only [prefixTrial,mem_support_bind_iff,support_map] at mem
  obtain ⟨⟨st,σ,log⟩,_,n,_,z,hz,rfl⟩ := mem
  exact supported p d (encode n) hash σ (P st n) q₂ hz got

omit [DecidableEq Address] [SampleableType N] in
private theorem average_cost {α β : Type} (draw : ProbComp α) (next : α → ProbComp (β × ℕ))
    (c : ℝ≥0∞) (bound : ∀ a, expectedCalls (next a) ≤ c) :
    expectedCalls (draw >>= next) ≤ c := by
  let : MeasurableSpace α := ⊤
  rw [expectedCalls_bind]
  calc
    _ ≤ ∫⁻ _, c ∂𝒟[draw] := lintegral_mono bound
    _ = c * 𝒟[draw] Set.univ := lintegral_const _
    _ ≤ c := mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)

theorem prefix_cost : expRuns PT ≤ (q₂ : ℝ≥0∞) + 7 := by
  rw [expRuns_eq_expectedCalls,prefixTrial]
  refine average_cost _ _ _ fun ⟨st,σ,log⟩ => ?_
  refine average_cost _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun z => (log,n,z)), ← expRuns_eq_expectedCalls]
  exact cost p d (encode n) hash σ (P st n) q₂

end DeviceBinding.SharpDate.Replay

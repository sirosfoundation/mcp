-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecSampleLaw

namespace DeviceBinding.SharpVec.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

open Honest.Online OracleComp OracleSpec ENNReal
open MeasureTheory Rewinding
variable {L N D : ℕ} {Msg St Nonce : Type}
variable (R : Registration L N D Msg) (V : Strategy L N D Msg St Nonce)
    [DecidableEq (Address L N D)] [SampleableType Nonce] (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => play R V q₂ limit


def Won (r : Trial L N D Msg Nonce) : Prop :=
  let p := R.parameters r.1.1
  Wins p r.1.1 r.1.2.1 (submit p (V.nonce p r.1.2.2.1) V.hash r.1.2.2.2)

/-- The three clients have different output types. The middle client
returns a tagged issuer-key or zero-numerator witness. -/
noncomputable def charge : ℝ≥0∞ :=
  Pr{let z ← R.sampled (client V q₂ limit credentialOut)}[forged (R.parameters z.1) z.1 z.2] +
  Pr{let z ← R.sampled (client V q₂ limit exceptionalOut)}[exceptional (R.parameters z.1) z.2] +
  Pr{let z ← R.sampled (client V q₂ limit relationOut)}[related (R.parameters z.1) z.2]

theorem at_key (k : Issuer) {U : Type} (out : Option (Report L N) → Option U) :
    let p := R.parameters k
    challenge p k (R.policy p) (client V q₂ limit out) =
      challenge p k (R.policy p) (reporter V.hash V.client (V.nonce p) V.prover q₂ limit out) :=
  Replay.challenge_at _ _ _ _ _ rfl

theorem charge_eq : Pr{let r ← T}[Won R V r] = charge R V q₂ limit := by
  simp only [play,charge,Registration.sampled,prEvent_bind_eq_sum_fintype,
    prEvent_map,← Finset.sum_add_distrib,← mul_add]
  apply Finset.sum_congr rfl
  intro k _
  let p := R.parameters k
  refine congrArg (HMul.hMul _) ?_
  rw [at_key,at_key,at_key]
  exact reductions_eq p V.hash k (R.policy p) V.client (V.nonce p) V.prover q₂ limit

omit [SampleableType Nonce] in
theorem split (r : Trial L N D Msg Nonce) {s : ℕ} (hist : History R V s r)
    (miss : Miss R V r) : NoPairs R V r ∨ Won R V r := by
  let k := r.1.1
  let p := R.parameters k
  exact scored p V.hash k (R.policy p) (V.nonce p) (R.blinding_nonzero k)
    (remove r) hist.1 ((miss_at R V k (remove r)).mp miss)

/-- Full original law, missed recovery, unsupported acceptance, cost, and
signing-call bounds on the same sampled experiment. The strategy and
every public projection are fixed before the key is drawn. -/
theorem recovery [Fintype Nonce] (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) :
    (forget <$> T =ᵈ original R V) ∧
    (∀ r ∈ support T, History R V s r) ∧
    Pr{let r ← T}[Miss R V r] ≤ Replay.price Nonce q₁ q₂ limit + charge R V q₂ limit ∧
    Pr{let z ← original R V}[NoRow R V z] ≤ Pr{let r ← T}[Miss R V r] ∧
    Replay.Costs q₁ q₂ limit (T) ∧
    (∀ cfg, R.Installed cfg → ∀ {U : Type} (out : Option (Report L N) → Option U),
      IsQueryBoundP (client V q₂ limit out cfg) (fun u => u.isRight = true) s) := by
  have law := original_law R V q₂ limit q₁ s h
  have hist := logged R V q₂ limit q₁ s h
  refine ⟨law,hist,?_,?_,runs R V q₂ limit q₁ s h,fun cfg hp {_} out =>
    calls R V q₂ limit q₁ s h cfg hp out⟩
  · rw [← charge_eq]
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add (missing_bound R V q₂ limit q₁ s h) le_rfl))
    exact fun r hr => split R V r (hist r hr)
  · rw [← law.prEvent_eq,prEvent_map]
    refine prEvent_mono _ _ _ fun r bad => ?_
    let k := r.1.1
    let p := R.parameters k
    exact (miss_at R V k (remove r)).mpr
      (unsupported_missed p V.hash k (R.policy p) (V.nonce p) (remove r) bad)

end DeviceBinding.SharpVec.Keyed.Sample

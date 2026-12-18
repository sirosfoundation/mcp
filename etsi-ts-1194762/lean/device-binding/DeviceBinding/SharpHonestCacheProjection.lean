-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCacheTrial

/-! Marginals of the recorded trial. Keeping the original through
replay also retains the actual pre-nonce state, cache and successful
log. All four laws are unconditional on acceptance. -/

namespace DeviceBinding.SharpDate.Keyed.Sample.Recorded
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest.Online OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw St N : Type} (R : Registration Raw) (V : Strategy Raw St N)
    [DecidableEq Address] [SampleableType N] (q₂ : ℕ) (limit : Option ℕ)

theorem full_proj :
    Prod.snd <$> full R V q₂ limit =ᵈ play R V q₂ limit := by
  cases limit <;> simp only [full,playAt,play,run,Replay.prefixTrial,Replay.cappedPrefix,
    map_bind,Functor.map_map] <;> exact EvalDistEq.rfl

theorem plain_proj :
    Prod.snd <$> plain R V =ᵈ original R V := by
  simp only [plain,originalAt,original,baseline,Replay.prefixOriginal,map_bind,Functor.map_map]
  exact EvalDistEq.rfl

theorem preserved (phase : ∀ params, R.Installed params → ∀ st n,
    IsQueryBoundP (V.prover params st n) (fun u => u.isRight = true) q₂) :
    (fun z => (z.1,forget z.2)) <$> full R V q₂ limit =ᵈ plain R V := by
  simp only [full,plain,playAt,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  let p := R.parameters k
  let put := fun z : Replay.Decor => ((st,σ),k,log,n,z)
  have bound := phase p (R.installed k) st n
  cases limit with
  | none =>
    have law := (Replay.original_law p (V.request p) (V.nonce p n) V.hash σ
      (V.prover p st n) q₂ bound).map put
    rw [Functor.map_map] at law
    exact law
  | some t =>
    have law := (Replay.capped_original p (V.request p) (V.nonce p n) V.hash σ
      (V.prover p st n) q₂ t bound).map put
    rw [Functor.map_map] at law
    exact law

theorem prefix_law :
    (fun z => (z.2.1,z.1.1,z.1.2,z.2.2.1)) <$> plain R V =ᵈ R.beginRun V.client := by
  simp only [plain,originalAt,Registration.beginRun,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  rw [map_eq_bind_pure_comp]
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ N) (pure (k,st,σ,log)))
  apply EvalDistEq.bind_right
  intro n
  let p := R.parameters k
  exact EvalDistEq.map_const (Replay.original p (V.request p) (V.nonce p n) V.hash σ
    (V.prover p st n)) (k,st,σ,log)

end DeviceBinding.SharpDate.Keyed.Sample.Recorded

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCacheTrial
import DeviceBinding.SharpReplayPrior
import DeviceBinding.SharpReplayCappedPrefix

/-! Charge actual contact at the accepted original, evaluated against
the cache returned by this very pre-nonce interaction. The same averaging
preserves the single timeout allowance, when a cap is present. -/

namespace DeviceBinding.SharpDate.Keyed.Sample.Recorded
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem average {A X Y : Type} (src : ProbComp A)
    (f : A → ProbComp X) (g : A → ProbComp Y)
    (E : X → Prop) (F : Y → Prop) (c : ℝ≥0∞)
    (each : ∀ a, Pr{let x ← f a}[E x] ≤ Pr{let y ← g a}[F y] + c) :
    Pr{let x ← src >>= f}[E x] ≤ Pr{let y ← src >>= g}[F y] + c := by
  have cmp := prEvent_bind_le_add3 src f g g E F (fun _ => False) c
    (fun a _ => by simpa using each a)
  simpa using cmp

private theorem stopped (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    [DecidableEq Address] (σ : Table) (P : Replay.Prover) (q t : ℕ)
    (E : Replay.Saved × ℕ → Prop) :
    Pr{let z ← Replay.cappedTrial p d n hash σ P q t}[E z] ≤
      Pr{let z ← Replay.trial p d n hash σ P q}[E z] + Replay.tail q t := by
  have over := (Pair.count_tail (Replay.trial p d n hash σ P q) (t+1) (Nat.succ_pos t)).trans
    (ENNReal.div_le_div_right (Replay.cost p d n hash σ P q) _)
  rw [(Replay.capped_law p d n hash σ P q t).prEvent_eq,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add le_rfl over))
  apply prEvent_mono
  intro r h
  by_cases off : t+1 < r.2
  · exact .inr off
  · exact .inl (by simpa only [FirstAccepting.RunLimit.keepOriginal,ite_eq_right off] using h)

variable {Raw St N : Type} (R : Registration Raw) (V : Strategy Raw St N)
    [DecidableEq Address] [SampleableType N] (q₂ : ℕ) (limit : Option ℕ)

/-- No bound on prior cells or signing calls is used here. Both probabilities
include all issuer choices, pre-nonce states, refusals and nonce outcomes. -/
theorem missing
    (phase : ∀ params, R.Installed params → ∀ st n,
      IsQueryBoundP (V.prover params st n) (fun u => u.isRight = true) q₂) :
    Pr{let z ← full R V q₂ limit}[NoPairs R V z.2] ≤
      Pr{let z ← plain R V}[contact R V z] + Replay.loss q₂ +
        (match limit with | none => 0 | some t => Replay.tail q₂ t) := by
  rw [full,plain,add_assoc]
  refine average _ _ _ _ _ _ fun k => ?_
  rw [playAt,originalAt]
  refine average _ _ _ _ _ _ ?_
  rintro ⟨st,σ,log⟩
  refine average _ _ _ _ _ _ fun n => ?_
  rw [prEvent_map,prEvent_map]
  let p := R.parameters k
  let d := V.request p
  let c := V.nonce p n
  let P := V.prover p st n
  have base := Replay.contact_missing p d V.hash σ c P q₂ k (phase p (R.installed k) st n)
  cases limit with
  | none =>
    simp only [add_zero]
    exact base
  | some t =>
    rw [← add_assoc]
    exact (stopped p d c V.hash σ P q₂ t _).trans (add_le_add base le_rfl)

end DeviceBinding.SharpDate.Keyed.Sample.Recorded

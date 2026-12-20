-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecRegistration
import DeviceBinding.SharpVecReplayRecovery
import DeviceBinding.SharpVecExplains

namespace DeviceBinding.SharpVec.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest.Online OracleComp OracleSpec ENNReal
open MeasureTheory Rewinding
variable {L N D : ℕ} {Msg St Nonce : Type}

/-- A public client fixed before the issuer draw. The issuer scalar in a
scored view is private challenger information. -/
structure Strategy (L N D : ℕ) (Msg St Nonce : Type) where
  client : Client L N D Msg St
  hash : Digest L N D
  nonce : Config L N D → Nonce → PluginNonce
  prover : Config L N D → St → Nonce → Replay.Prover L N D

structure Budgets (R : Registration L N D Msg) (V : Strategy L N D Msg St Nonce)
    (q₁ q₂ s : ℕ) : Prop where
  injective : ∀ p, R.Installed p → Function.Injective (V.nonce p)
  prior : ∀ p, R.Installed p → IsQueryBoundP (V.client p) (· matches .inl (.inr _)) q₁
  phase : ∀ p, R.Installed p → ∀ st n,
    IsQueryBoundP (V.prover p st n) (fun u => u.isRight = true) q₂
  signs : ∀ p, R.Installed p → IsQueryBoundP (V.client p) (fun u => u.isRight = true) s

abbrev Issuer := BLSScalarˣ
abbrev Trial (L N D : ℕ) (Msg Nonce : Type) :=
  (Issuer × Log L Msg × Nonce × Replay.Saved L N D) × ℕ
abbrev View (L N D : ℕ) (Msg Nonce : Type) := Issuer × Original L N D Msg Nonce

def attach (k : Issuer) (r : Run L N D Msg Nonce) : Trial L N D Msg Nonce := ((k,r.1),r.2)
def remove (r : Trial L N D Msg Nonce) : Run L N D Msg Nonce := (r.1.2,r.2)
def forget (r : Trial L N D Msg Nonce) : View L N D Msg Nonce := (r.1.1, Replay.project (remove r))

variable (R : Registration L N D Msg) (V : Strategy L N D Msg St Nonce)
    [DecidableEq (Address L N D)] [SampleableType Nonce] (q₂ : ℕ) (limit : Option ℕ)

variable (k : Issuer)
local notation "p" => R.parameters k
local notation "I" => start p k (R.policy p) V.client

noncomputable def run : ProbComp (Run L N D Msg Nonce) :=
  Replay.play p V.hash I (V.nonce p) (V.prover p) q₂ limit

noncomputable def baseline : ProbComp (Original L N D Msg Nonce) :=
  Replay.prefixOriginal p V.hash I (V.nonce p) (V.prover p)

noncomputable def play : ProbComp (Trial L N D Msg Nonce) := do
  let key ← keys
  attach key <$> run R V q₂ limit key

noncomputable def original : ProbComp (View L N D Msg Nonce) := do
  let key ← keys
  Prod.mk key <$> baseline R V key

def History (s : ℕ) (r : Trial L N D Msg Nonce) : Prop :=
  let cfg := R.parameters r.1.1
  Replay.History cfg r.1.1 (R.policy cfg) V.client s r.1.2.1

def Miss (r : Trial L N D Msg Nonce) : Prop :=
  let cfg := R.parameters r.1.1
  let n := V.nonce cfg r.1.2.2.1
  Replay.Accepted cfg n V.hash r.1.1 r.1.2.2.2.1 ∧
    ¬ Framed cfg n V.hash r.1.1 (R.policy cfg) r.1.2.1 r.1.2.2.2

def NoRow (z : View L N D Msg Nonce) : Prop :=
  let cfg := R.parameters z.1
  unsupported cfg V.hash z.1 (R.policy cfg) (V.nonce cfg) z.2

omit [DecidableEq (Address L N D)] [SampleableType Nonce] in
theorem miss_at (r : Run L N D Msg Nonce) :
    Miss R V (attach k r) ↔ missed p V.hash k (R.policy p) (V.nonce p) r :=
  and_congr_right (fun ok => not_congr (framed_iff _ _ _ _ _ _ _ ok))

noncomputable def client {T : Type} (out : Option (Report L N) → Option T) :
    Provider L N D Msg T :=
  fun cfg => reporter V.hash V.client (V.nonce cfg) V.prover q₂ limit out cfg

theorem calls (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) (cfg : Config L N D)
    (hp : R.Installed cfg) {T : Type} (out : Option (Report L N) → Option T) :
    IsQueryBoundP (client V q₂ limit out cfg) (fun u => u.isRight = true) s :=
  reporter_calls cfg V.hash V.client (V.nonce cfg) V.prover q₂ limit s (h.signs cfg hp) out

theorem point [Fintype Nonce] (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) :
    (Replay.project <$> run R V q₂ limit k =ᵈ baseline R V k) ∧
    (∀ r ∈ support (run R V q₂ limit k), History R V s (attach k r)) ∧
    Pr{let r ← run R V q₂ limit k}[Miss R V (attach k r)] ≤ Replay.price Nonce q₁ q₂ limit +
      reductions p V.hash k (R.policy p) V.client (V.nonce p) V.prover q₂ limit ∧
    Replay.Costs q₁ q₂ limit (run R V q₂ limit k) := by
  have hp := R.installed k
  obtain ⟨eq,hist,miss,_,_,cost⟩ :=
    Keyed.recovery p V.hash k (R.policy p) (V.nonce p) V.client V.prover q₂ limit
      (R.blinding_nonzero k) (h.injective _ hp) q₁ (h.prior _ hp) (h.phase _ hp) s (h.signs _ hp)
  refine ⟨eq,fun r hr => (hist r hr).1,?_,cost⟩
  rw [prEvent_congr _ _ _ (miss_at R V k)]
  exact miss

end DeviceBinding.SharpVec.Keyed.Sample

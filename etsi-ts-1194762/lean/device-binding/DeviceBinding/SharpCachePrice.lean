-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCacheTrial

/-! The prior term prices actual accepted contact. Separate sufficient
bounds use the number of occupied addresses or a set of nonce values
covering the cache for the actual request. -/

namespace DeviceBinding.SharpDate.Keyed.Sample.Recorded
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online
open ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw St N : Type} (R : Registration Raw) (V : Strategy Raw St N)
    [DecidableEq Address] [SampleableType N] (q₂ : ℕ) (limit : Option ℕ)
    (k : BLSScalarˣ)
local notation "p" => R.parameters k
local notation "pre" => start (p) k (R.policy (p)) V.client
local notation "d" => V.request (p)
local notation "enc" => V.nonce (p)
local notation "prv" => V.prover (p)

variable [Fintype N]

def Price (m : ℕ) : Prop :=
  ∀ k : BLSScalarˣ, ∀ z ∈ support (start (R.parameters k) k
    (R.policy (R.parameters k)) V.client),
    Pr{let n ← $ᵗ N}[Replay.Occupied (R.parameters k) (V.request (R.parameters k))
      V.hash z.2.1 (V.nonce (R.parameters k) n)] ≤ (m : ℝ≥0∞) / Fintype.card N

theorem price_cells (m : ℕ) (inj : ∀ params, R.Installed params →
    Function.Injective (V.nonce params))
    (size : ∀ k : BLSScalarˣ, ∀ z ∈ support (start (R.parameters k) k
      (R.policy (R.parameters k)) V.client), CacheSize z.2.1 m) :
    Price R V m :=
  fun l z hz => Replay.prior_fee _ _ _ z.2.1 _ (inj _ (R.installed l)) m (size l z hz)

def Covered (pub : Parameters) (req : Request) (hash : Digest) (σ : Table)
    (encode : N → PluginNonce) (m : ℕ) : Prop :=
  ∃ ns : Finset N, ns.card ≤ m ∧ ∀ n, Replay.Occupied pub req hash σ (encode n) → n ∈ ns

theorem price_nonces (m : ℕ)
    (covers : ∀ k : BLSScalarˣ, ∀ z ∈ support (start (R.parameters k) k
      (R.policy (R.parameters k)) V.client), Covered (R.parameters k)
        (V.request (R.parameters k)) V.hash z.2.1 (V.nonce (R.parameters k)) m) :
    Price R V m := by
  classical
  intro l z hz
  obtain ⟨ns,count,subset⟩ := covers l z hz
  rw [SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast (Finset.card_le_card (fun n hn =>
    subset n (Finset.mem_filter.mp hn).2)).trans count

theorem price (m : ℕ) (small : Price R V m) :
    Pr{let z ← plain R V}[contact R V z] ≤ (m : ℝ≥0∞) / Fintype.card N := by
  rw [plain]
  apply prEvent_bind_le_of_forall_le
  intro l
  rw [originalAt]
  apply prEvent_bind_le_of_support
  rintro ⟨st,σ,log⟩ hz
  have cost := small l _ hz
  let q := R.parameters l
  let hit := fun n => Replay.Occupied q (V.request q) V.hash σ (V.nonce q n)
  refine le_trans ?_ cost
  let attemptAt := fun n => (fun o => ((st,σ),l,log,n,o)) <$>
    Replay.original q (V.request q) (V.nonce q n) V.hash σ (V.prover q st n)
  let singleton := fun n : N => (pure n : ProbComp N)
  have term (n : N) (_ : n ∈ support ($ᵗ N)) :
      Pr{let z ← attemptAt n}[contact R V z] ≤ Pr{let a ← singleton n}[hit a] + 0 +
        Pr{let _ ← singleton n}[False] := by
    by_cases h : hit n
    · exact (prEvent_le_one _).trans (by simp [singleton,h])
    · suffices Pr{let z ← attemptAt n}[contact R V z] = 0 by rw [this]; exact zero_le
      unfold attemptAt
      rw [prEvent_map,prEvent_eq_zero_iff]
      intro o _ he
      exact he.2 (Replay.untouched q (V.request q) V.hash σ (V.nonce q n) h o.1)
  simpa [singleton,attemptAt,hit,q] using prEvent_bind_le_add3 ($ᵗ N) attemptAt singleton singleton
    (contact R V) hit (fun _ => False) 0 term

end DeviceBinding.SharpDate.Keyed.Sample.Recorded

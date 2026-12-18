-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyCover
import DeviceBinding.SharpPrivacySupplied
import DeviceBinding.SharpPrivacyRetries

/-! Public sampling from an enumerable prior. Wrong guesses produce an
outer timeout only. Each retry starts from the same public table. A
refusal inside the target wallet is a successful sample. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open ENNReal Session

namespace Supplied
open SignatureRetry MeasureTheory

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (start : Honest.Table) [DecidableEq Address]

variable (book : Finset FieldWord)
local notation "Try" => attempt p d n hash cyclic start book

noncomputable def limited (t : ℕ) : ProbComp (Option Full) :=
  cappedDeviceSignature Try t

noncomputable def timeoutFee (m t : ℕ) : ℝ≥0∞ :=
  (1 - (((m + 1 : ℕ) : ℝ≥0∞)^3)⁻¹)^t

omit [DecidableEq Address] in
theorem timeout_mono {m l : ℕ} (size : l ≤ m) (t : ℕ) :
    timeoutFee l t ≤ timeoutFee m t := by
  apply pow_le_pow_left'
  apply tsub_le_tsub_left
  apply ENNReal.inv_le_inv.mpr
  apply pow_le_pow_left'
  exact Nat.cast_le.mpr (Nat.add_le_add_right size 1)

variable (w : Credential) (x : BLSScalar) (ok : Honest.Ready p d w x)

local notation "Real" => observed p d n hash cyclic w x start
local notation "Run" => limited p d n hash cyclic start book

local instance : MeasurableSpace (Option Full) := ⊤

/-- The expected cost is expressed as a sum of timeout probabilities.
The apparent success tag is external to the retained wallet observation. -/
theorem retry_cost (exact : Alphabet.Exact book Try Real) :
    eventual Try = 𝒟[some <$> Real] ∧
    (∑' t : ℕ, Pr{let z ← Run t}[z = none]) = ((book.card + 1 : ℕ) : ℝ≥0∞)^3 ∧
    ∀ t, Pr{let z ← Run t}[z = none] = timeoutFee book.card t ∧
      tv (Run t) (some <$> Real) = timeoutFee book.card t :=
  ⟨Alphabet.first_success _ _ _ exact,Alphabet.expected _ _ _ exact,fun t =>
    ⟨Alphabet.timeout _ _ _ exact t,Alphabet.capped_tv _ _ _ exact t⟩⟩

include ok

theorem cost (cover : Covers start book) :
    eventual Try = 𝒟[some <$> Real] ∧
    (∑' t : ℕ, Pr{let z ← Run t}[z = none]) = ((book.card + 1 : ℕ) : ℝ≥0∞)^3 ∧
    ∀ t, Pr{let z ← Run t}[z = none] = timeoutFee book.card t ∧
      tv (Run t) (some <$> Real) = timeoutFee book.card t :=
  retry_cost p d n hash cyclic start book w x (event p d n hash cyclic start book w x ok cover)

variable (keys : List Address)
local notation "C" => Cover.book start keys
local notation "Public" => limited p d n hash cyclic start C

theorem public_list (listed : ∀ j, (start j).isSome → j ∈ keys) (m : ℕ) (size : keys.length ≤ m) :
    eventual (attempt p d n hash cyclic start C) = 𝒟[some <$> Real] ∧
    (∑' t : ℕ, Pr{let z ← Public t}[z = none]) ≤ ((m + 1 : ℕ) : ℝ≥0∞)^3 ∧
    ∀ t, tv (Public t) (some <$> Real) ≤ timeoutFee m t := by
  obtain ⟨success,count,cut⟩ :=
    cost p d n hash cyclic start C w x ok (Cover.covers start keys listed)
  have length := (Cover.card_le start keys).trans size
  refine ⟨success,count.trans_le ?_,fun t => (cut t).2.trans_le (timeout_mono length t)⟩
  apply pow_le_pow_left'
  exact Nat.cast_le.mpr (Nat.add_le_add_right length 1)

end Supplied
end DeviceBinding.SharpDate.Privacy

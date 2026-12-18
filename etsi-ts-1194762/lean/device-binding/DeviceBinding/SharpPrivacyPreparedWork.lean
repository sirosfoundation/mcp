-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyPreparedRate
import DeviceBinding.SharpPrivacySparse

/-! Draw a public preparation once. When the metadata is available,
any trial after the first requires a public commitment match. The
filtering event is larger than an actual address collision. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open ENNReal Session

namespace Cover.Prepared
open Supplied

variable (index : Metadata) (d : Request) (n : PluginNonce)
    (start : Honest.Table) (keys : List Address) (p : Parameters)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
local notation "P" => samplePoints p

variable (count : Points → ℕ)
    (small : ∀ v, count v ≤ (book index d n start keys v.commitment).card)

include small

theorem height (m : ℕ) (size : keys.length ≤ m) : ∀ v, count v ≤ m :=
  fun v => (small v).trans ((card_le index d n start keys v.commitment).trans
    ((List.length_filter_le _ _).trans size))

theorem cold : ∀ v, ¬ (book index d n start keys v.commitment).Nonempty → count v = 0 := by
  intro v hv
  have E := Finset.not_nonempty_iff_eq_empty.mp hv
  have N := small v
  rwa [E,Finset.card_empty,Nat.le_zero] at N

include cyclic

theorem mean_cost (known : Known index d n start keys) {m : ℕ} (size : keys.length ≤ m) :
    average P (fun v => work (count v)) ≤
      1 + (work m - 1) * ((m : ℝ≥0∞) / blsOrder) := by
  have bound := average_work P (fun v => (book index d n start keys v.commitment).Nonempty) count m
    (height index d n start keys count small m size) (cold index d n start keys count small)
  exact bound.trans (add_le_add le_rfl (mul_le_mul' le_rfl
    (match_le index d n start keys p cyclic known size)))

theorem mean_timeout (known : Known index d n start keys) {m : ℕ} (size : keys.length ≤ m)
    (t : ℕ) :
    average P (fun v => timeoutFee (count v) (t+1)) ≤
      timeoutFee m (t+1) * ((m : ℝ≥0∞) / blsOrder) := by
  have bound := average_timeout P (fun v => (book index d n start keys v.commitment).Nonempty) count m
    (height index d n start keys count small m size) (cold index d n start keys count small) t
  exact bound.trans (mul_le_mul' le_rfl (match_le index d n start keys p cyclic known size))

end Cover.Prepared
end DeviceBinding.SharpDate.Privacy

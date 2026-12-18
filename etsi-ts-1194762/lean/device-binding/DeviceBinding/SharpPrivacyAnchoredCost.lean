-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyAnchoredTV
import DeviceBinding.SharpPrivacyPreparedWork

/-! The exact expected number of public attempts, by the sum of the
actual timeout probabilities at every cutoff. The public point draw
is outside the retries. A genuine wallet stop consumes a single attempt. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace Supplied

open Alphabet (Labels Words)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (start : Table) (book : Finset FieldWord)


namespace Anchored

open MeasureTheory SignatureRetry

variable (books : BlsG1 → Finset FieldWord)

variable [DecidableEq Address]

def count (v : Points) : ℕ := (active (books v.commitment) v).card

omit [DecidableEq Address] in
theorem count_le (v : Points) : count books v ≤ (books v.commitment).card := by
  unfold count active
  split
  · exact le_rfl
  · exact Nat.zero_le _

omit [DecidableEq Address] in
theorem time_eq (v : Points) (t : ℕ) :
    timeoutAt books t v = timeoutFee (count books v) t := rfl

omit [DecidableEq Address] in
theorem sum_at (v : Points) :
    (∑' t, timeoutAt books t v) = work (count books v) := by
  unfold timeoutAt
  rw [ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (Alphabet.bounded_price _),
    Alphabet.price,inv_inv]
  rfl

variable (w : Credential) (x : BLSScalar)

theorem expected (ok : Honest.Ready p d w x)
    (cover : ∀ j, Fits p d n hash cyclic start (books j) j) :
    (∑' t, Pr{let z ← capped p d n hash cyclic start books t}[z = none]) =
      average (samplePoints p) (fun v => work (count books v)) := by
  let : MeasurableSpace Points := ⊤
  simp_rw [timeout p d n hash cyclic start books w x ok cover]
  unfold Session.average
  rw [← lintegral_tsum]
  · simp_rw [sum_at]
  · exact fun _ => Measurable.of_discrete.aemeasurable

variable (index : Cover.Prepared.Metadata) (keys : List Address)

local notation "Filtered" => Cover.Prepared.book index d n start keys
local notation "Public" => capped p d n hash cyclic start Filtered
local notation "Real" => observed p d n hash cyclic w x start

variable (ok : Honest.Ready p d w x)
    (sound : Cover.Prepared.Sound index)
    (listed : ∀ j, (start j).isSome → j ∈ keys)
    (known : Cover.Prepared.Known index d n start keys)
    {m : ℕ} (size : keys.length ≤ m)

include ok sound listed known size

theorem cost_bound :
    (∑' t, Pr{let z ← Public t}[z = none]) ≤
      1 + (work m - 1) * ((m : ℝ≥0∞) / blsOrder) := by
  rw [expected p d n hash cyclic start Filtered w x ok
    (fits p d n hash cyclic start index keys sound listed)]
  exact Cover.Prepared.mean_cost index d n start keys p cyclic
    (count Filtered) (count_le Filtered) known size

theorem tv_bound (t : ℕ) :
    tv (Public (t+1)) (some <$> Real) ≤
      timeoutFee m (t+1) * ((m : ℝ≥0∞) / blsOrder) := by
  rw [filtered_tv p d n hash cyclic start w x ok _ index keys sound listed]
  exact Cover.Prepared.mean_timeout index d n start keys p cyclic
    (count Filtered) (count_le Filtered) known size t

end Anchored
end Supplied

end DeviceBinding.SharpDate.Privacy

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyNormalized
import DeviceBinding.SignatureRetry

/-! Reject only the outer screening failures. The same public prior
is supplied independently to each fresh attempt. Reuse the generic
option-valued retry operator. No device action occurs here. The cost
is in attempts and makes direct rejection sampling impractical. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace FixedPrior

namespace Normalized

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (start : Table) [DecidableEq Address]

local notation "Empty" => (fun _ : Address => (none : Option FieldWord))

open SignatureRetry MeasureTheory

local notation "Try" => attempt p d n hash cyclic start

noncomputable def capped (t : ℕ) : ProbComp (Option Full) :=
  cappedDeviceSignature Try t

variable (w : Credential) (x : BLSScalar) (ok : Honest.Ready p d w x)
include ok

local notation "Real" => observed p d n hash cyclic w x start

theorem rejected : failureMass Try = 1 - price := by
  rw [← acceptance p d n hash cyclic start w x ok,← prEvent_not_eq_one_sub]
  exact prEvent_congr _ _ _ (fun _ => not_not.symm)

theorem tail (t : ℕ) :
    Pr{let z ← capped p d n hash cyclic start t}[z = none] = (1 - price)^t := by
  exact (capped_failureMass Try t).trans
    (congrArg (fun u => u ^ t) (rejected p d n hash cyclic start w x ok))

/-- The expected number of independent attempts through first
success, in tail-sum form. A genuine wallet abort counts as success. -/
theorem expected_attempts :
    (∑' t : ℕ, Pr{let z ← capped p d n hash cyclic start t}[z = none]) =
      (2 : ℝ≥0∞)^1152 := by
  simp_rw [tail p d n hash cyclic start w x ok]
  rw [ENNReal.tsum_geometric,ENNReal.sub_sub_cancel ENNReal.one_ne_top price_le_one,
    price,inv_inv]

local instance : MeasurableSpace (Option Full) := ⊤

/-- The first success has the exact wallet law with the outer
success tag, including all of its original decision and cache data. -/
theorem first_success : eventual Try = 𝒟[some <$> Real] := by
  ext s hs
  rw [eventual_eq_conditional,rejected p d n hash cyclic start w x ok,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top price_le_one,
    smul_apply,smul_eq_mul,accepted,Measure.restrict_apply hs]
  let test := fun z : Option Full => z ∈ s ∩ ({none} : Set (Option Full))ᶜ
  have E := event p d n hash cyclic start w x ok test (fun h => h.2 rfl)
  change price⁻¹ * 𝒟[Try] {z | test z} = 𝒟[some <$> Real] {z | z ∈ s}
  rw [← prEvent_eq_evalDist_of_discrete Try test,
    ← prEvent_eq_evalDist_of_discrete _ (fun z => z ∈ s),E,
    ← mul_assoc,ENNReal.inv_mul_cancel price_ne_zero price_ne_top,one_mul,prEvent_map]
  apply prEvent_congr
  exact fun _ => ⟨fun h => h.1,fun h => ⟨h,by simp⟩⟩

theorem cutoff_tv (t : ℕ) :
    (𝒟[capped p d n hash cyclic start t]).statEDist (𝒟[some <$> Real]) = (1 - price)^t := by
  have pos : failureMass Try < 1 := by
    rw [rejected p d n hash cyclic start w x ok]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero price_ne_zero
  rw [← first_success p d n hash cyclic start w x ok,capped,
    capped_eventual_tv Try pos,rejected p d n hash cyclic start w x ok]

end Normalized
end FixedPrior

end DeviceBinding.SharpDate.Privacy

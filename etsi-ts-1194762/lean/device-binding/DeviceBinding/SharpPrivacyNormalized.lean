-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyNormalization

/-! A public mathematical simulator for a single fixed prior. Condition
the public empty-table experiment on passing a screen of mass 2⁻¹¹⁵².
The outer option alone records failure of the screen. A genuine wallet
abort is an ordinary successful sample, including the preparation and
unchanged table. This is a distributional result without a feasible
sampling claim. -/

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

/-- No credential, signing access or issuer secret. Every new attempt
starts from the same public prior without committing any failed screen. -/
noncomputable def candidate : ProbComp (Option Observation) :=
  simulateFront p d n hash cyclic Empty >>= transfer p d n hash start

noncomputable def attempt : ProbComp (Option Full) :=
  Option.map reported <$> candidate p d n hash cyclic start

/-- Only the public attempt is normalized. The public fallback is
unreachable for every public setup supporting a ready credential. -/
noncomputable def simulator : PMF Full :=
  conditioned (attempt p d n hash cyclic start) (priorFull p d n hash cyclic start)

variable (w : Credential) (x : BLSScalar)
local notation "Real" => observed p d n hash cyclic w x start
local notation "Try" => attempt p d n hash cyclic start
local notation "Public" => simulator p d n hash cyclic start

theorem candidate_law (ok : Honest.Ready p d w x) :
    candidate p d n hash cyclic start =ᵈ
      (withFront p d n hash cyclic w start >>= Screen.priced) :=
  ((withFront_law p d n hash cyclic w Empty ok.issued ok.lower ok.upper
    (empty_clear p d n hash cyclic w)).symm.bind_left
      (transfer p d n hash start)).trans
        (FixedPrior.law p d n hash cyclic w start)

/-- Every event on retained presentations, including a real abort,
scales by precisely the same strictly positive constant. -/
theorem event (ok : Honest.Ready p d w x) (E : Option Full → Prop) (miss : ¬ E none) :
    Pr{let z ← Try}[E z] = price * Pr{let z ← Real}[E (some z)] := by
  rw [attempt,prEvent_map,(candidate_law p d n hash cyclic start w x ok).prEvent_eq,
    selected _ (fun z => E (Option.map reported z)) miss,
    observed,report_law p d n hash cyclic w x start ok,prEvent_map]
  rfl

theorem acceptance (ok : Honest.Ready p d w x) :
    Pr{let z ← Try}[z ≠ none] = price := by
  rw [event p d n hash cyclic start w x ok (fun z => z ≠ none) (fun h => h rfl)]
  simp

theorem mass_law (ok : Honest.Ready p d w x) (a : Full) :
    mass Try a = price * Pr{let z ← Real}[z = a] := by
  have E := event p d n hash cyclic start w x ok (fun z => z = some a)
    (fun h => by cases h)
  simpa only [mass,Option.some.injEq] using E

theorem total (ok : Honest.Ready p d w x) :
    (∑' a, mass Try a) = price := by
  simp_rw [mass_law p d n hash cyclic start w x ok]
  rw [ENNReal.tsum_mul_left,tsum_prEvent_eq_one,mul_one]

/-- Every prior, with the five points and digest retained even on
genuine rejection, the actual proof if released, full final table,
and the actual keyed verifier invocation or absence thereof. -/
theorem exact_full (ok : Honest.Ready p d w x) :
    Public = law Real :=
  normalize Try _ Real (mass_law p d n hash cyclic start w x ok)

theorem output (ok : Honest.Ready p d w x) (a : Full) :
    Public a = Pr{let z ← Real}[z = a] := by
  rw [exact_full p d n hash cyclic start w x ok]
  rfl

end Normalized
end FixedPrior

end DeviceBinding.SharpDate.Privacy

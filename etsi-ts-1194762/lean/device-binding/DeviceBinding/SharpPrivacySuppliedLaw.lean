-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFiltered
import DeviceBinding.SharpPrivacyNormalization

/-! Normalize only the public attempt. It can use the distinct old
replies of the public request and nonce, a larger finite cover or a
complete book. The normalization factor can change, while the result
is identical to the actual law in every case. -/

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


private theorem rate_ok : Alphabet.price book ≠ 0 ∧ Alphabet.price book ≠ ∞ := by
  have h : ((book.card + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero book.card
  exact ⟨ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ h)⟩

variable [DecidableEq Address]

local notation "Try" => attempt p d n hash cyclic start book

/-- A public mathematical one-show law. The supplied words, visible
parameters and original table suffice. On the scope of exact_full the
positive mass witness excludes the fallback. -/
noncomputable def simulator : PMF Full :=
  FixedPrior.Normalized.conditioned Try (priorFull p d n hash cyclic start)

variable (w : Credential) (x : BLSScalar)

local notation "Real" => observed p d n hash cyclic w x start
local notation "Public" => simulator p d n hash cyclic start book

theorem mass_law (ok : Honest.Ready p d w x)
    (cover : Eligible p d n hash cyclic start book) (a : Full) :
    FixedPrior.Normalized.mass Try a = Alphabet.price book * Pr{let z ← Real}[z = a] := by
  have E := Scoped.event p d n hash cyclic start book w x ok cover (fun z => z = some a)
    (fun h => by cases h)
  simpa only [FixedPrior.Normalized.mass,Option.some.injEq] using E

theorem total (ok : Honest.Ready p d w x) (cover : Eligible p d n hash cyclic start book) :
    (∑' a, FixedPrior.Normalized.mass Try a) = Alphabet.price book := by
  simp_rw [mass_law p d n hash cyclic start book w x ok cover]
  rw [ENNReal.tsum_mul_left,tsum_prEvent_eq_one,mul_one]

theorem exact_full (ok : Honest.Ready p d w x)
    (cover : Eligible p d n hash cyclic start book) :
    Public = FixedPrior.Normalized.law Real := by
  have cnt := total p d n hash cyclic start book w x ok cover
  have finite : (∑' a, FixedPrior.Normalized.mass Try a) ≠ 0 ∧
      (∑' a, FixedPrior.Normalized.mass Try a) ≠ ∞ := by
    rw [cnt]
    exact rate_ok book
  rw [simulator, FixedPrior.Normalized.conditioned, dite_eq_left finite]
  ext a
  rw [PMF.normalize_apply,cnt,mass_law p d n hash cyclic start book w x ok cover,
    mul_comm (Alphabet.price book), mul_assoc,
    ENNReal.mul_inv_cancel (rate_ok book).1 (rate_ok book).2,mul_one]
  rfl

theorem cover_independent (ok : Honest.Ready p d w x)
    (cover : Eligible p d n hash cyclic start book) (other : Finset FieldWord)
    (alt : Eligible p d n hash cyclic start other) :
    Public = simulator p d n hash cyclic start other :=
  (exact_full p d n hash cyclic start book w x ok cover).trans
    (exact_full p d n hash cyclic start other w x ok alt).symm

theorem filtered_full (index : Cover.Metadata) (keys : List Address)
    (ok : Honest.Ready p d w x) (sound : Cover.Sound index)
    (listed : Scoped.Listed d n start index keys) :
    simulator p d n hash cyclic start (Cover.book start (keys.filter (Cover.keep index d n))) =
      FixedPrior.Normalized.law Real :=
  exact_full p d n hash cyclic start _ w x ok
    (Scoped.selected p d n hash cyclic start index keys sound listed)

end Supplied

end DeviceBinding.SharpDate.Privacy

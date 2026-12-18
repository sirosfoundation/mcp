-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyAnchoredCap
import DeviceBinding.SharpPrivacyCharge
import DeviceBinding.SharpPrivacyPreparedCover

/-! The precise loss of a public cutoff is the probability of visible
outer timeout. A genuine stopped preparation is an ordinary sample.
Use the same points across guesses and average only after the fixed
preparation comparison. The table in the real target is the actual
wallet's initial and final logical table. -/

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

variable (w : Credential) (x : BLSScalar) (ok : Honest.Ready p d w x)
    (cover : ∀ j, Fits p d n hash cyclic start (books j) j) (t : ℕ)

local notation "Real" => observed p d n hash cyclic w x start
local notation "Try" => capped p d n hash cyclic start books t
local notation "Limit" => limited p d n hash cyclic start books t
local notation "Test" => (fun a : Option Full => a = none)

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

include ok cover in
theorem at_draw (rho shift : BLSScalar) (r₁ r₂ : BLSScalarˣ) :
    Exact.Charge Test (Limit (walletPoints p n w (blank shift r₁ r₂) rho))
      (some <$> read p d n hash cyclic start w rho shift r₁ r₂) := by
  have E := exact_read p d n hash cyclic start _ w rho shift r₁ r₂
    ok.lower ok.upper (cover _)
  constructor
  · exact ((Alphabet.capped_tv _ _ _ E t).trans
      (Alphabet.timeout _ _ _ E t).symm).le
  · simp

include ok cover in
theorem tv_timeout : tv Try (some <$> Real) = Pr{let z ← Try}[z = none] := by
  let : MeasurableSpace (Option Full) := ⊤
  have L := points_law p n w cyclic ok.issued Limit
  have R := (observed_law p d n hash cyclic start w x ok).symm.map some
  simp only [map_bind] at R
  rw [capped,← L.prEvent_eq,show tv _ _ = _ from measureETVDist_congr L.symm R.symm]
  apply Exact.Charge.exact_tv (test := Test)
  apply Exact.Charge.bind
  intro rho
  apply Exact.Charge.bind
  intro shift
  apply Exact.Charge.bind
  intro r₁
  apply Exact.Charge.bind
  intro r₂
  exact at_draw p d n hash cyclic start books w x ok cover t rho shift r₁ r₂

include ok cover in
theorem capped_tv : tv Try (some <$> Real) =
    average (samplePoints p) (timeoutAt books t) :=
  (tv_timeout p d n hash cyclic start books w x ok cover t).trans
    (timeout p d n hash cyclic start books w x ok cover t)

variable (index : Cover.Prepared.Metadata) (keys : List Address)

local notation "Filtered" => Cover.Prepared.book index d n start keys

omit [DecidableEq Address] in
theorem fits (sound : Cover.Prepared.Sound index)
    (listed : ∀ j, (start j).isSome → j ∈ keys) :
    ∀ j, Fits p d n hash cyclic start (Filtered j) j :=
  fun j => Cover.Prepared.fits index d n p hash cyclic start keys j sound listed

include ok in
theorem filtered_tv (sound : Cover.Prepared.Sound index)
    (listed : ∀ j, (start j).isSome → j ∈ keys) :
    tv (capped p d n hash cyclic start Filtered t) (some <$> Real) =
      average (samplePoints p) (timeoutAt Filtered t) :=
  capped_tv p d n hash cyclic start Filtered w x ok
    (fits p d n hash cyclic start index keys sound listed) t

end Anchored
end Supplied

end DeviceBinding.SharpDate.Privacy

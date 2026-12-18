-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyAnchoredRead

/-! A public cutoff samples points once and never resamples them. Each
failed guess restarts from the same table. The timeout probability
averages a point-specific power of the miss rate over one point draw. -/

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

noncomputable def limited (t : ℕ) (v : Points) : ProbComp (Option Full) :=
  cappedDeviceSignature (attempt p d n hash cyclic start (books v.commitment) v) t

noncomputable def capped (t : ℕ) : ProbComp (Option Full) :=
  samplePoints p >>= limited p d n hash cyclic start books t

noncomputable def timeoutAt (t : ℕ) (v : Points) : ℝ≥0∞ :=
  (1 - Alphabet.price (active (books v.commitment) v)) ^ t

variable (w : Credential) (x : BLSScalar)

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

include cyclic in
omit [DecidableEq Address] in
theorem supported (ok : Honest.Ready p d w x) (v : Points) (h : v ∈ support (samplePoints p)) :
    ∃ (rho shift : BLSScalar) (r₁ r₂ : BLSScalarˣ),
      walletPoints p n w (blank shift r₁ r₂) rho = v := by
  have E := points_law p n w cyclic ok.issued (pure : Points → ProbComp Points)
  rw [bind_pure] at E
  rw [← support_eq_of_evalDistEq E] at h
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨rho,_,shift,_,r₁,_,r₂,_,e⟩ := h
  exact ⟨rho,shift,r₁,r₂,e.symm⟩

theorem timeout_at (ok : Honest.Ready p d w x) (cover : ∀ j, Fits p d n hash cyclic start (books j) j)
    (t : ℕ) (v : Points) (h : v ∈ support (samplePoints p)) :
    Pr{let z ← limited p d n hash cyclic start books t v}[z = none] =
      timeoutAt books t v := by
  obtain ⟨rho,shift,r₁,r₂,rfl⟩ := supported p d n cyclic w x ok v h
  exact Alphabet.timeout _ _ _ (exact_read p d n hash cyclic start _ w
    rho shift r₁ r₂ ok.lower ok.upper (cover _)) t

theorem timeout (ok : Honest.Ready p d w x) (cover : ∀ j, Fits p d n hash cyclic start (books j) j) (t : ℕ) :
    Pr{let z ← capped p d n hash cyclic start books t}[z = none] =
      average (samplePoints p) (timeoutAt books t) := by
  let : MeasurableSpace Points := ⊤
  rw [capped,prEvent_bind_eq_lintegral_of_discrete]
  apply lintegral_congr_ae
  exact ae_evalDist_of_forall_mem_support (samplePoints p)
    (timeout_at p d n hash cyclic start books w x ok cover t)

end Anchored
end Supplied

end DeviceBinding.SharpDate.Privacy

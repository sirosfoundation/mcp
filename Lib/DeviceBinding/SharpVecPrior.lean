-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecAttemptLaw
import DeviceBinding.SharpPrivacyCost

/-! Public sampling for one presentation with a finite cover of all
old words. Using the full alphabet in the equality proof needs no
restriction on the prior table, but has an enormous trial cost.
An explicit smaller cover gives the stated smaller cost. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec
open SharpDate.Privacy.Alphabet (Exact positive_price finite_price price)
open SharpDate.Privacy.Supplied (timeoutFee)
open SignatureRetry MeasureTheory ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem cancel {A : Type} (book : Finset FieldWord) (draw : ProbComp (Option A))
    (X Y : ProbComp A) (hx : Exact book draw X) (hy : Exact book draw Y) : X =ᵈ Y := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro z
  have E := (hx (· = some z) (Option.some_ne_none z ∘ Eq.symm)).symm.trans
    (hy (· = some z) (Option.some_ne_none z ∘ Eq.symm))
  have T := congrArg (fun y : ℝ≥0∞ => (price book)⁻¹ * y) E
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel (positive_price book) (finite_price book),
    one_mul,Option.some.injEq] using T

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)] (start : Honest.Table L N D)
    (book : Finset FieldWord) (w : Honest.Credential L) (x : BLSScalar)

local notation "Try" => attempt p n hash cyclic start book
local notation "Real" => observed p n hash cyclic w x start

noncomputable def limited (seen : Fin D → BLSScalar) (t : ℕ) :
    ProbComp (Option (Full L N D)) :=
  cappedDeviceSignature (Try seen) t

local notation "Run" => limited p n hash cyclic start book (revealed p w)
local instance : MeasurableSpace (Option (Full L N D)) := ⊤

theorem cost (ok : Honest.Ready p w x) (cover : Covers start book) :
    eventual (Try (revealed p w)) = 𝒟[some <$> Real] ∧
    (∑' t : ℕ, Pr{let z ← Run t}[z = none]) = ((book.card + 1 : ℕ) : ℝ≥0∞)^3 ∧
    ∀ t, Pr{let z ← Run t}[z = none] = timeoutFee book.card t ∧
      tv (Run t) (some <$> Real) = timeoutFee book.card t := by
  have h := attempt_exact p n hash cyclic start book w x ok cover
  exact ⟨SharpDate.Privacy.Alphabet.first_success _ _ _ h,
    SharpDate.Privacy.Alphabet.expected _ _ _ h,fun t =>
    ⟨SharpDate.Privacy.Alphabet.timeout _ _ _ h t,SharpDate.Privacy.Alphabet.capped_tv _ _ _ h t⟩⟩

/-- All occupied cells are allowed. The disclosure equality is
ordered, and no equality of hidden attributes or tags is required. -/
theorem full_two (other : Honest.Credential L) (ok : Honest.Ready p w x)
    (ok' : Honest.Ready p other x) (same : revealed p w = revealed p other) :
    Real =ᵈ observed p n hash cyclic other x start := by
  let allWords : Finset FieldWord := Finset.univ
  have cover : Covers start allWords := fun _ _ _ => Finset.mem_univ _
  have one := attempt_exact p n hash cyclic start allWords w x ok cover
  have two := attempt_exact p n hash cyclic start allWords other x ok' cover
  rw [same] at one
  exact cancel _ _ _ _ one two

end DeviceBinding.SharpVec.Privacy

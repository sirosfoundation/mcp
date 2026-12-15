-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmSampledRecovery

/-! # Limited joint recovery before the real PS applicant draws its tape

The same event requires acceptance of the original, exactly one
successful record, and recovery of that original. The scan terms
are averaged over the actual tape including aborted attempts. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT Nonce : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => Family.Decorated 2 (Packet L N D k Msg)
local notation "X" => C.pair e
local notation "J" => C.toConfig.signer e base


open ENNReal
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
    [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg]
    (ok : C.Ready M) (inj : Function.Injective (fun n => (pack n).val))
local notation "enc" => (fun n => Subtype.val (pack n))
local notation "A" => fun t => C.issueAndPresent e cyclic M pack digest t
local notation "Trial" => fun t => Pair.onlineOriginal X J ((A) t)
local notation "Good" => fun z => Pair.Accepted X (C.binds enc) z ∧ Prod.fst (Prod.snd z) = [M]
variable (n : ℕ)
local notation "Earn" => fun t => Pair.onlineCapped X J ((A) t) 3 n
local notation "Cost" => fun t => Pair.onlineLimitedScans X J ((A) t) 3 (n+1)
local notation "DA" => C.directTapes (Ready.count ok)
local notation "noise" => (6 * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord
local notation "tailCost" => (7 : ℝ≥0∞) / ((n+1 : ℕ) : ℝ≥0∞)
include ok inj

theorem liveLimited :
    Pr{let z ← C.tapes >>= (Earn)}[¬ ((Good) z.1.1 ∧ C.Recovered e enc z.1)] ≤
      (blsOrder : ℝ≥0∞)⁻¹ + (noise + tailCost) + Session.average C.tapes Cost := by
  refine (mixRetained C.tapes (Trial) (Earn) (fun z => z.1.1)
    (Good) (fun z => C.Recovered e enc z.1) _ _ (Cost) ?_ ?_
    (C.liveCompleteness e base cyclic M pack digest ok)).2
  · intro t
    obtain ⟨s,a,b⟩ := C.callBounds e cyclic M pack digest t
    exact (C.capped e base enc ((A) t) 0 3 1 n s inj a b).1
  · intro t
    obtain ⟨s,a,b⟩ := C.callBounds e cyclic M pack digest t
    have h := (C.capped e base enc ((A) t) 0 3 1 n s inj a b).2.1
    refine le_trans ?_ (h.trans (le_of_eq ?_))
    · exact prEvent_mono _ _ _ fun z hz => ⟨hz.1.1,hz.2⟩
    · norm_num
      ac_rfl

theorem directLimited :
    Pr{let z ← (DA) >>= (Earn)}[¬ ((Good) z.1.1 ∧ C.Recovered e enc z.1)] ≤
      (noise + tailCost) + Session.average (DA) Cost := by
  have all : Pr{let z ← (DA) >>= (Trial)}[¬ (Good) z] ≤ 0 := by
    rw [prEvent_not_eq_one_sub,C.directLive e base cyclic M pack digest ok]
    simp
  rw [← zero_add (noise + tailCost)]
  refine (mixRetained (DA) (Trial) (Earn) (fun z => z.1.1)
    (Good) (fun z => C.Recovered e enc z.1) _ (noise + tailCost) (Cost) ?_ ?_ all).2
  · intro t
    obtain ⟨s,a,b⟩ := C.callBounds e cyclic M pack digest t
    exact (C.capped e base enc ((A) t) 0 3 1 n s inj a b).1
  · intro t
    obtain ⟨s,a,b⟩ := C.callBounds e cyclic M pack digest t
    have h := (C.capped e base enc ((A) t) 0 3 1 n s inj a b).2.1
    refine le_trans ?_ (h.trans (le_of_eq ?_))
    · exact prEvent_mono _ _ _ fun z hz => ⟨hz.1.1,hz.2⟩
    · norm_num
      ac_rfl

omit ok in
theorem tape_cap (μ : ProbComp C.Tape) :
    (∀ z ∈ support (μ >>= (Earn)), z.2 ≤ n+1) ∧
    ((fun z => z.1.1) <$> (μ >>= (Earn)) =ᵈ μ >>= (Trial)) := by
  constructor
  · intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨t,_,ht⟩ := hz
    obtain ⟨s,a,b⟩ := C.callBounds e cyclic M pack digest t
    exact (C.capped e base enc ((A) t) 0 3 1 n s inj a b).2.2 z ht
  · rw [map_bind]
    apply EvalDistEq.bind_right
    intro t
    obtain ⟨s,a,b⟩ := C.callBounds e cyclic M pack digest t
    exact (C.capped e base enc ((A) t) 0 3 1 n s inj a b).1

end DeviceBinding.PSDatePm.Config

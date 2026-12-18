-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileExample
import DeviceBinding.SharpHonestWarmPrefix
import DeviceBinding.SharpPrivacyRowPrefixView
import DeviceBinding.SharpReplayRational

/-! Two distinct holders with a genuine saved DATE query. Compare
the complete public prefix and presentation, and separately the
pre-nonce issuer marginal and the actual recovery on honest tapes. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Example

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
    [DecidableEq Address]
local notation "R" => PairTest.registration b
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "F" => Warm.rules hash
local notation "Q" => Row.cell b hash old
local notation "Read" => (StateT.run (roStep Q) (fun _ => none) : ProbComp (FieldWord × Table))
local notation "S" => Prefix.scope F (fun _ => none)
local notation "Paid" => Prefix.realView Draw Regs F
local notation "Sim" => Prefix.publicView Draw Regs F Read
local notation "D" => tv (Paid X Read) Sim
local notation "A" => (1 - Honest.fee)^3
local notation "π" => Replay.HonestRun.hitRate
local notation "T" => Prefix.runs Draw Regs F

omit [DecidableEq Address] in
theorem prior_below_acceptance : NonceContact.fee32 1 < A := by
  have large : (2 : ℝ≥0∞) ≤ blsOrder :=
    by exact_mod_cast (show 2 ≤ blsOrder by decide)
  have lower : (2 : ℝ≥0∞)⁻¹ ≤ 1 - Honest.fee := by
    exact ENNReal.one_sub_inv_two.symm.le.trans
      (tsub_le_tsub_left (ENNReal.inv_le_inv.mpr large) _)
  refine lt_of_lt_of_le ?_ (ENNReal.pow_le_pow_left lower)
  rw [NonceContact.fee32,Nat.cast_one,div_eq_mul_inv,one_mul,← ENNReal.inv_pow,
    ENNReal.inv_lt_inv]
  exact_mod_cast (show (2 : ℕ)^3 < 2^256 * blsOrder^3 by decide)

noncomputable def recovered (i : Inputs ℕ) : ℝ≥0∞ :=
  Pr{let z ← T i Read}[Prefix.accepts F i z ∧ Prefix.returns F i z]

/-- Equality of the two observable laws coexists with positive contact
for the suppressing simulator and positive exact recovery for each
holder. A different public simulator has the independent cutoff bound. -/
theorem holders :
    (Paid X Read =ᵈ Paid Y Read) ∧
    0 < D ∧ D ≤ NonceContact.fee32 1 ∧
    recovered b hash old X = (A - D) * π ∧
    recovered b hash old Y = (A - D) * π ∧
    0 < (A - D) * π ∧
    ∀ i, i = X ∨ i = Y → ∀ t,
      tv (Row.expose Timeout.includeReal <$> Paid i Read)
        (Row.retainedAfter b hash old t) ≤ Supplied.timeoutFee 1 (t+1) / blsOrder := by
  obtain ⟨hit,upper,agree⟩ := contact_price b hash old
  obtain ⟨left,right⟩ := covered b hash
  have ret := fun i h => (Prefix.show_law Draw Regs F i Read 1 (size b hash old) h).delivery
  refine ⟨Prefix.same Draw Regs F X Y Read left right,hit,upper,ret X left,?_,
    ENNReal.mul_pos (tsub_pos_of_lt (lt_of_le_of_lt upper prior_below_acceptance)).ne'
      Replay.HonestRun.hitRate_pos.ne',fun i h t => Row.prefix_live b hash old i h t⟩
  rw [agree]
  exact ret Y right

variable (t : Tape Fixture.request) (fallback : Packet)
local notation "V" => Warm.strategy b hash old t fallback

/-- The scored prefix law agrees even on refusal. Only the issuer,
reply, earlier cache and log are compared across the two programs.
The adversarial game additionally runs its own continuation. -/
theorem issuance (limit : Option ℕ) :
    (Warm.project <$> T X Read =ᵈ (R).beginRun (Warm.ask b hash old)) ∧
    Pr{let z ← T X Read}[(Warm.project z).2.1 = none] = Honest.fee ∧
    Pr{let z ← Sample.play (R) V 3 limit}[z.1.2.1 = []] = Honest.fee ∧
    ∀ z ∈ support (T X Read), z.1.2 Q = some z.1.1 ∧
      CacheSize z.1.2 1 ∧ ¬ CacheSize z.1.2 0 := by
  have h := Warm.prefix_marginal b hash old
  refine ⟨h,?_,Warm.refusal b hash old t fallback limit,?_⟩
  · have eq := h.prEvent_eq (fun z => z.2.1 = none)
    rw [prEvent_map] at eq
    exact eq.trans (Warm.sampled_refusal b hash old)
  · intro z hz
    rw [Prefix.runs,Prefix.afterRead,mem_support_bind_iff] at hz
    obtain ⟨a,ha,step⟩ := hz
    rw [support_map] at step
    obtain ⟨_,_,rfl⟩ := step
    exact (Row.support_prior b hash old ha).2

end Example

end DeviceBinding.SharpDate.Profile

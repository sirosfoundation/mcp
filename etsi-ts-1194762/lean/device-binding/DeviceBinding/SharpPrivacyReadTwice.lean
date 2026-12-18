-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyReadNonce
import DeviceBinding.SharpPrivacyReadCommon
import DeviceBinding.SharpPrefixTwice

/-! The two-tag functional digest from IssuerRow. The two possible
DATE payloads give one global metadata index before issuer sampling.
Only one address is actually read, twice. The single-show simulation
gets a nonce charge. The common two-request comparison below uses the
existing bound without that improvement. -/

namespace DeviceBinding.SharpDate.Profile.Lookups.Twice
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (old : Replay.Nonce32)
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 old
local notation "H" => IssuerRow.exampleDigest b
local notation "F" => Warm.rules H
local notation "L" => path b H old
local notation "A" => IssuerRow.addr b H old

private def frozen (v : BindingDigest) : Digest := fun _ _ _ _ => v

def metadata : Cover.Metadata :=
  fun a => if a = Row.oldBytes b (frozen 0) old ∨ a = Row.oldBytes b (frozen 1) old
    then some (D,N) else none

local notation "M" => metadata b old

theorem metadata_sound : Cover.Sound M := by
  intro a d n h
  unfold metadata at h
  split at h
  next ok =>
    cases h
    rcases ok with rfl | rfl
    · exact Cover.Prepared.scope_sound _ (Row.sound b (frozen 0) old) _ _ _
        (by rw [Cover.Prepared.scope,Row.indexed]; rfl)
    · exact Cover.Prepared.scope_sound _ (Row.sound b (frozen 1) old) _ _ _
        (by rw [Cover.Prepared.scope,Row.indexed]; rfl)
  next => cases h

theorem metadata_at (p : Parameters) :
    M (Row.oldBytes b (fun _ => H p) old) = some (D,N) := by
  unfold metadata
  apply ite_eq_left
  by_cases eq : p.issuer = (Fixture.sharp b).issuer
  · have E : (fun _ => H p) = frozen 0 := by
      funext _ _ _ _
      exact ite_eq_left eq
    exact Or.inl (congrArg (fun h => Row.oldBytes b h old) E)
  · have E : (fun _ => H p) = frozen 1 := by
      funext _ _ _ _
      exact ite_eq_right eq
    exact Or.inr (congrArg (fun h => Row.oldBytes b h old) E)

theorem nonce_iff (p : Parameters) (n : PluginNonce) :
    ReadList.relevant F M L p n ↔ n = N := by
  have E : Cover.keep M D n (A p) = true ↔ n = N := by
    rw [IssuerRow.addr,Row.encoded,Cover.keep,metadata_at]
    change decide ((D).context.index = (D).context.index ∧
      (D).context.attributeName = (D).context.attributeName ∧
      (D).context.params = (D).context.params ∧ (D).lo = (D).lo ∧
      (D).hi = (D).hi ∧ n = N) = true ↔ _
    simp
  change (∃ a ∈ [A p,A p], Cover.keep M D n a = true) ↔ _
  simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self,exists_eq_left] using E

local notation "Eps" => ((2 : ℝ≥0∞)^256)⁻¹

theorem rare : ReadList.Rare F M L Eps := by
  intro p
  exact (prEvent_congr (Row.nonce p) _ (fun n => n = N) (nonce_iff b old p)).trans_le
    (Row.nonce_mass old p).le

variable [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "Q" => read L
local notation "Both" => AfterKey.both Draw Regs Q F X Y

theorem nonce_live (i : Inputs ℕ) (which : i = X ∨ i = Y) (t : ℕ) :
    tv (ReadList.embed <$> AfterKey.realView Draw Regs Q F i)
      (simulate Draw Regs F L M (t+1)) ≤ Eps * (7/8 : ℝ≥0∞)^(t+1) := by
  rw [← Row.row_fee]
  refine ReadList.nonce_live Draw Regs F i M L 1 Eps
    (fun p => (distinct b H old p).le) (rare b old) (metadata_sound b old) ?_ 2
    (fun p => (length b H old p).le) t
  rcases which with rfl | rfl
  · exact (Example.covered b H).1
  · exact (Example.covered b H).2

theorem nonce_common (k : ℕ) :
    (Both false =ᵈ Both true) ∧ ∀ side,
    tv (ReadList.keepBoth <$> Both side) (ReadList.common Draw Regs F X Y M L (8*k)) ≤
      ((2 : ℝ≥0∞)^k)⁻¹ :=
  ReadList.common_dyadic Draw Regs F X Y M L 1 (metadata_sound b old)
    (fun p => (distinct b H old p).le) (Example.covered b H).1 (Example.covered b H).2 k

end DeviceBinding.SharpDate.Profile.Lookups.Twice

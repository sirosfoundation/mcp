-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1AdaptiveTwoCredential
import DeviceBinding.G1AdaptiveOracle
import DeviceBinding.FourWalletJoint

/-! # Repeated use of the registered six-message example

The observer re-reads one BBS cell that was already present before the
first request. After a successful return and after an abort it may choose
different nonces. Both traces include the initial query and both calls. -/

namespace DeviceBinding.AcceptedTranscript.FourWallet.Parameters

open G9 CanonicalFourSlot G2 G1 G1.Adaptive Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

variable (p : Parameters) (read : DisclosureScalarMap 6) (n : Bool → Nonce)

noncomputable def historyFamily : Family Bool 4 6 cfg where
  count := fun _ => 6
  hidden := fun _ => 6
  coefficients := fun _ => 1
  source := fun r => p.base read (n r)
  date := fun _ => FourWallet.date
  pm := fun _ => p.pm
  context := fun r => p.context read (n r)
  pub := fun r => p.publicData read (n r)

private abbrev D := Reply 4 cfg
private abbrev A := FieldWord × D

private def askAgain (t : ByteArray) (s : Bool) : Observer D (Bool × Bool) :=
  (fun _ => (s,s)) <$> (liftM (OracleSpec.query (spec := unifSpec + (Key →ₒ A))
    (.inr (scalarKey 0 t))) : Observer D A)

private theorem askAgain_budget (t : ByteArray) (s : Bool) :
    IsQueryBoundP (askAgain t s) (· matches .inr _) 1 := by
  rw [askAgain, isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

/-- Select request false first. At the second call select true exactly
when the first visible return contained a presentation. -/
noncomputable def historyStep (t : ByteArray) : Step Bool Bool Visible (Reply 4 cfg) where
  ask := interleave (askAgain t)
  queries := 1
  bounded := interleave_bounded _ _ (askAgain_budget t)
  observe := fun _ _ z => z.1.isSome
  maxSets := 32
  fixedLoss := max ((p.historyFamily read n).fixed false) ((p.historyFamily read n).fixed true)

def oneCell (t : ByteArray) (a : FieldWord × Reply 4 cfg) : MixedTable 4 cfg :=
  Function.update (fun _ => none) (scalarKey 0 t) (some a)

private def onePrior (t : ByteArray) : PriorAddresses := ⟨{t}, ∅, ∅, []⟩

private theorem covers_one (t : ByteArray) (a : A) :
    (onePrior t).Covers (oneCell t a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    by_cases h : q = t
    · exact Finset.mem_singleton.mpr h
    simp [oneCell, Function.update_of_ne ((scalarKey_inj 0).ne h)] at hq
  · intro q hq
    simp [oneCell, Function.update_of_ne (scalarKey_ne_of_slot_ne (show (1 : Fin 3) ≠ 0 by decide) q t)] at hq
  · intro q hq
    simp [oneCell, Function.update_of_ne (scalarKey_ne_of_slot_ne (show (2 : Fin 3) ≠ 0 by decide) q t)] at hq
  · intro q hq
    simp [oneCell, Function.update_of_ne (scalarKey_ne_device 0 t q).symm] at hq

variable (d : {s : P256Scalar // s ≠ 0}) (e : BLSScalar)
local notation "F" => p.historyFamily read n
local notation "cred" => credential d p.gen p.domain p.x e

private theorem history_eligible (ok : p.Signable d e) (t : ByteArray) (r : Bool) :
    (F).Eligible cred p.x p.bp₂ (p.historyStep read n t) r := by
  refine ⟨rfl, rfl, p.disclosure_match read (n r) d e, p.pseudonym_match read (n r) d e,
    p.admitted read (n r) d e ok, le_rfl, ?_⟩
  cases r
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem history_valid (ok : p.Signable d e) (t : ByteArray) (a : A) :
    let step := p.historyStep read n t
    OnPath ((F).sim p.x) ((F).Eligible cred p.x p.bp₂) [step, step] false (oneCell t a) := by
  intro step q _
  refine ⟨p.history_eligible read n d e ok t q.1, ?_⟩
  intro z _ q' _
  exact ⟨p.history_eligible read n d e ok t q'.1, fun _ _ => trivial⟩

/-- Two actual credentials under the same issuer, each used twice, from
the same occupied BBS cell. The two device keys and signature exponents
may differ. The nonce policy includes reuse of the very same request. -/
theorem twoRegisteredHistories
    (d₀ d₁ : {s : P256Scalar // s ≠ 0}) (e₀ e₁ : BLSScalar)
    (ok₀ : p.Signable d₀ e₀) (ok₁ : p.Signable d₁ e₁)
    (t : ByteArray) (a : FieldWord × Reply 4 cfg) :
    let step := p.historyStep read n t
    let calls := [step, step]
    viewDistance (run ((F).real (credential d₀ p.gen p.domain p.x e₀)) calls false (oneCell t a))
      (run ((F).real (credential d₁ p.gen p.domain p.x e₁)) calls false (oneCell t a)) ≤
      2 * (callLoss step.fixedLoss 2 1 + callLoss step.fixedLoss 6 34) := by
  intro step calls
  have bound := (F).adaptiveTwoCredentialPrivacy _ _ p.x p.bp₂ tomHT_ne_zero
    (show 0 < 4 * 2 by decide) calls false (oneCell t a)
    (p.history_valid read n d₀ e₀ ok₀ t a) (p.history_valid read n d₁ e₁ ok₁ t a)
    (onePrior t) (covers_one t a)
  simp only [calls, cumulativeLoss, add_zero] at bound
  exact bound

end DeviceBinding.AcceptedTranscript.FourWallet.Parameters

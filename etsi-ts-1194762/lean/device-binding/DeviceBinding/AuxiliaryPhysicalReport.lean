-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryOriginalMarginal

/-! Run both passes as one client of the public SHA and randomized signer.
The replay's changed SHAKE answer is local to the second pass. This lets
the auxiliary-table experiment retain the complete physical signing log. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private def useShake (shake : ByteArray → Prefix128) : QueryImpl Client (OracleComp Client)
  | .inr (.inr key) => pure (shake key)
  | t => Client.query t

private theorem fixed_useShake {A : Type} (table : ByteArray → BindingDigest)
    (initial changed : ByteArray → Prefix128) (P : OracleComp Client A) :
    fixedClient table initial (simulateQ (useShake changed) P) = fixedClient table changed P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [fixedClient]
  | query_bind t next ih =>
    simp only [fixedClient, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    have answer : simulateQ (fixedClientImpl table initial) (useShake changed t) =
        fixedClientImpl table changed t := by
      rcases t with p | ((k | ⟨dst, msg⟩) | k) <;>
        simp [useShake, fixedClientImpl]
    rw [answer]
    exact bind_congr ih

/-- The signer receives all uncached requests. Memoized signing replies
and wallet coins pass from the original run into the second run. -/
def physicalReportClient {A B : Type} (wallet : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) :
    OracleComp Client ((A × SigningLog) × (B × SigningLog)) := do
  let (original, memo) ← tapePass wallet (fixedTape.empty, fun _ => none)
  let (child, _) ← simulateQ (useShake (choose original).1) (tapePass (choose original).2 memo)
  pure (original, child)

theorem physicalReportClient_fixed {A B : Type} (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (wallet : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B) :
    fixedClient table shake (physicalReportClient wallet choose) = physicalPair table shake wallet choose := by
  simp only [physicalReportClient, physicalPair, fixedClient, simulateQ_bind, simulateQ_pure]
  apply bind_congr
  rintro ⟨original, memo⟩
  rw [show simulateQ (fixedClientImpl table shake)
          (simulateQ (useShake (choose original).1) (tapePass (choose original).2 memo)) = _
        from fixed_useShake table shake (choose original).1 (tapePass (choose original).2 memo)]
  rfl

/-- Specializing a single sampled auxiliary family to any original public
table yields the entire physical report: both responses, both logical
pass logs, and the final state of the physical signing oracle. -/
theorem physicalReport_law {limbs reps : Nat} {A B : Type}
    (outside : ByteArray → BindingDigest) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (wallet : OracleComp Client A)
    (choose : A × SigningLog → (ByteArray → Prefix128) × OracleComp Client B)
    (initialLog : SigningLog) (world : World limbs reps) :
    (fun F => F world) <$> signedOutputs outside secret shake (physicalReportClient wallet choose) initialLog =ᵈ
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ sha outside world) secret)
        (physicalPair (sha outside world) shake wallet choose)).run initialLog := by
  rw [← physicalReportClient_fixed]
  exact signedOutputs_marginal outside secret shake _ initialLog world

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

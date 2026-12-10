-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousForgeryOutput
import DeviceBinding.AnonymousMatchedRecovery

/-! # Obtaining a multi-user forgery from the physical observation pair

Test the registered signature search at each honest public point. An issuer
log lookup and an auxiliary BBS observation are used only to *prove* that a
passing candidate exists. The output algorithm requires neither.
-/

namespace DeviceBinding.AnonymousEnrollment
open Socket CanonicalFourSlot SharedShaReplay
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {honest controlled L limbs coreCount : Nat} {G1 Tom Out PK Nonce : Type}
variable {cfg : TransferConfig} {profile : Profile} {schema : Schema L cfg.bx limbs}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

abbrev ForgeryOutput (honest : Nat) := Fin honest × Signing.Signature P256Scalar

/-- Only honest public points, the physical pair, and signing-call history are
needed to test the candidates. The target digest and K are read from the original. -/
noncomputable def physicalForgery (valid : cfg.Valid) (keys : Fin honest → PublicKey)
    (accepted : RetainedAcceptance G1 L limbs) (a physical : Obs) (logs : Logs honest) :
    Option (ForgeryOutput honest) := by
  classical
  let candidates := (List.finRange honest).filterMap fun who =>
    (ShakeFork.registeredSearch (profile := profile) pg v valid (keys who).val a physical).1.map
      (fun sig => (who,sig))
  exact candidates.find? fun os => decide (accepted.SignatureFits (keys os.1).val os.2 ∧
    Signing.Fresh (logs os.1) accepted.view.target.message os.2)

/-- The chosen output is a genuine strong forgery in the attributed key's
full history. The caller supplies the original message hash read. -/
theorem physicalForgery_sound (valid : cfg.Valid) (keys : Fin honest → PublicKey)
    (accepted : RetainedAcceptance G1 L limbs) (a physical : Obs) (logs : Logs honest)
    (out : ForgeryOutput honest) (hash : ByteArray → P256Scalar)
    (digest : hash accepted.view.target.message = InnerDigestSigning.p256Representative accepted.digest)
    (returned : physicalForgery (profile := profile) pg v valid keys accepted a physical logs = some out) :
    Signing.ClaimWin p256XModOrder p256Generator (keys out.1).val hash (logs out.1)
      ⟨accepted.view.target.message,out.2,accepted.view.target.presentedK⟩ := by
  classical
  unfold physicalForgery at returned
  have check := List.find?_some returned
  change decide (_ ∧ _) = true at check
  obtain ⟨fits,fresh⟩ := of_decide_eq_true check
  exact ⟨by simpa only [digest] using fits.1, by simpa only [digest] using fits.2, fresh⟩

theorem physicalForgery_complete (valid : cfg.Valid) (keys : Fin honest → PublicKey)
    (accepted : RetainedAcceptance G1 L limbs) (a physical : Obs) (logs : Logs honest)
    (who : Fin honest) (sig : Signing.Signature P256Scalar)
    (candidate : (ShakeFork.registeredSearch (profile := profile) pg v valid (keys who).val a physical).1 = some sig)
    (fits : accepted.SignatureFits (keys who).val sig)
    (fresh : Signing.Fresh (logs who) accepted.view.target.message sig) :
    (physicalForgery (profile := profile) pg v valid keys accepted a physical logs).isSome := by
  classical
  apply List.find?_isSome.mpr
  refine ⟨(who,sig), List.mem_filterMap.mpr ⟨who,List.mem_finRange who,?_⟩,decide_eq_true ⟨fits,fresh⟩⟩
  simp [candidate]

/-- Every full-log-fresh, explained honest output of the actual matched
recovery suffices for the public physical scan, even if it returns a
different valid forgery first. No guessing factor occurs in this implication. -/
theorem physicalForgery_of_matched (valid : cfg.Valid) (orig : Original schema PK Nonce G1 honest controlled)
    (accepted : RetainedAcceptance G1 L limbs) (a physical : Obs) (second : Option (v.scalar 0).Proof)
    (replayOnly : Logs honest) (row : Issuance orig.registry schema) (w : Recovery L limbs) (who : Fin honest)
    (owner : row.owner = .inl who)
    (returned : matchedRecovery (profile := profile) pg v valid orig a physical second = some (row,w))
    (explains : Explains pg orig accepted w row) (fresh : FullSignatureFresh orig replayOnly who accepted w.signature) :
    (physicalForgery (profile := profile) pg v valid (fun i => orig.registry.publicKey (.inl i))
      accepted a physical (LogViews.mk orig.originalLogs replayOnly).full).isSome := by
  have scan : (ShakeFork.registeredSearch (profile := profile) pg v valid row.record.publicKey a physical).1 =
      some w.signature := by
    cases second with
    | none => simp [matchedRecovery] at returned
    | some b =>
      cases h : SharedShaReplay.AuxiliaryCommon.bbsExtract pg v a b with
      | key e => simp [matchedRecovery,h] at returned
      | genRel coeffs => simp [matchedRecovery,h] at returned
      | sig ops m A e =>
        cases found : firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement a.output)) m with
        | none => simp [matchedRecovery,h,found] at returned
        | some row' =>
          cases scan : (ShakeFork.registeredSearch (profile := profile) pg v valid row'.record.publicKey a physical).1 with
          | none => simp [matchedRecovery,h,found,scan] at returned
          | some sig =>
            simp [matchedRecovery,h,found,scan] at returned
            obtain ⟨rfl,rfl⟩ := returned
            exact scan
  rw [row.publicKey_matches, owner] at scan
  have fits := explains.signature
  rw [row.publicKey_matches, owner] at fits
  exact physicalForgery_complete pg v valid _ accepted a physical _ who w.signature scan fits fresh

end DeviceBinding.AnonymousEnrollment

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentAccountability
import DeviceBinding.AuxiliaryPreNonceIssuance
import DeviceBinding.SelectedRecoveryRelations

/-! # Attributing the public-hash extractor's actual return

The original BBS proof and a searched second proof determine the full vector
and its ordered openings. The first matching successful row supplies the
key for the physical signature search. The reader correspondence below is
pointwise in the retained original and the selected original observation.
-/

namespace DeviceBinding.AnonymousEnrollment
open Socket CanonicalFourSlot SharedShaReplay SharedShaReplay.AuxiliaryCommon

variable {honest controlled L limbs coreCount : Nat} {G1 Tom Out PK Nonce : Type}
variable {cfg : TransferConfig} {profile : Profile} {schema : Schema L cfg.bx limbs}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Search newest successful issuance first, comparing the entire BBS vector. -/
def firstIssuedRow {registry : Registry honest controlled} (rows : List (Issuance registry schema))
    (domain : BLSScalar) (messages : Fin L → BLSScalar) : Option (Issuance registry schema) :=
  rows.find? fun row => decide (row.record.domain = domain ∧ row.record.messages = messages)

theorem firstIssuedRow_some {registry : Registry honest controlled} {rows : List (Issuance registry schema)}
    {domain : BLSScalar} {messages : Fin L → BLSScalar} {row : Issuance registry schema}
    (found : firstIssuedRow rows domain messages = some row) :
    row ∈ rows ∧ row.record.domain = domain ∧ row.record.messages = messages :=
  ⟨List.mem_of_find?_eq_some found, of_decide_eq_true (List.find?_some
    (p := fun r : Issuance registry schema => decide (r.record.domain = domain ∧ r.record.messages = messages)) found)⟩

/-- Keep the core openings at exactly the EV-3 positions read by the device. -/
def orderedCoreOpenings (ops : DeviceOpenings) (j : Fin limbs) : BLSScalar × BLSScalar :=
  ops.getD (v.codec.request.corePosition j).val (0, 0)

/-- Source correspondence and the original EV-3 reads at this observation. -/
structure MatchedOriginal (orig : Original schema PK Nonce G1 honest controlled)
    (accepted : RetainedAcceptance G1 L limbs) (a : Obs) : Prop where
  retained : orig.accepted = some accepted
  view : accepted.view = canonicalAcceptedView v.device a.output orig.issuerDomain schema.deviceIndex
  digest : accepted.digest = a.inner
  domain : v.core.domain ((v.scalar 0).statement a.output) = orig.issuerDomain
  decoded : v.core.commitments ((v.scalar 0).statement a.output) =
    List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement a.output)).coreCommitments
  indexCount : (v.core.committedIndexes ((v.scalar 0).statement a.output)).length = coreCount
  positions : ∀ j, (v.core.committedIndexes ((v.scalar 0).statement a.output))[(v.codec.request.corePosition j).val]'
      (by simpa only [indexCount] using (v.codec.request.corePosition j).isLt) = schema.deviceIndex j

private theorem MatchedOriginal.openings {orig : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {a : Obs} (src : MatchedOriginal pg v orig accepted a)
    (ops : DeviceOpenings) (m : Fin L → BLSScalar)
    (opened : List.Forall₂ (Opens pg) (v.core.commitments ((v.scalar 0).statement a.output)) ops)
    (values : ops.map Prod.fst = (v.core.committedIndexes ((v.scalar 0).statement a.output)).map m) :
    ∀ j, Opens pg (accepted.view.commitments j) (orderedCoreOpenings pg v ops j) ∧
      (orderedCoreOpenings pg v ops j).1 = m (accepted.view.signedIndex j) := by
  rw [src.view]
  rw [src.decoded] at opened
  intro j
  let pos := v.codec.request.corePosition j
  have within : pos.val < ops.length := by simp [← opened.length_eq]
  have hc : pos.val < (List.ofFn
      (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement a.output)).coreCommitments).length := by
    simp
  have hi : pos.val < (v.core.committedIndexes ((v.scalar 0).statement a.output)).length := by
    simpa only [src.indexCount] using pos.isLt
  have eqAt := congrArg (fun l : List BLSScalar => l[pos.val]?) values
  have valAt : ops[pos.val].1 = m ((v.core.committedIndexes ((v.scalar 0).statement a.output))[pos.val]) := by
    simpa [List.getElem?_map, List.getElem?_eq_getElem within, List.getElem?_eq_getElem hi] using eqAt
  have op := (List.forall₂_iff_get.mp opened).2 pos.val hc within
  constructor
  · change Opens pg ((DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement a.output)).coreCommitments pos)
      (ops.getD pos.val (0, 0))
    rw [List.getD_eq_getElem _ _ within]
    simpa using op
  · change (ops.getD pos.val (0, 0)).1 = m (schema.deviceIndex j)
    rw [List.getD_eq_getElem _ _ within, valAt, src.positions j]

/-- Postprocess a real searched BBS sibling and the physical device sibling.
A failed search has no recovered witness. -/
noncomputable def matchedRecovery (valid : cfg.Valid)
    (orig : Original schema PK Nonce G1 honest controlled) (a physical : Obs)
    (second : Option (v.scalar 0).Proof) : Option (Issuance orig.registry schema × Recovery L limbs) := do
  let proof ← second
  let .sig ops messages _ _ := bbsExtract pg v a proof | none
  let row ← firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement a.output)) messages
  let signature ← (ShakeFork.registeredSearch (profile := profile) pg v valid row.record.publicKey a physical).1
  pure (row, ⟨messages, orderedCoreOpenings pg v ops, signature⟩)

theorem matchedRecovery_explains (valid : cfg.Valid) (k : I.K)
    {orig : Original schema PK Nonce G1 honest controlled} {accepted : RetainedAcceptance G1 L limbs}
    {a physical : Obs} (src : MatchedOriginal pg v orig accepted a)
    {second : (v.scalar 0).Proof} (pair : BbsPairAt pg v a second)
    (key : v.core.pk ((v.scalar 0).statement a.output) = I.pk k)
    {row : Issuance orig.registry schema} {w : Recovery L limbs}
    (returned : matchedRecovery (profile := profile) pg v valid orig a physical (some second) = some (row,w)) :
    Explains pg orig accepted w row := by
  have sound := v.core.sound k _ _ second key pair
  change coreHolds _ _ _ _ _ _ _ _ (bbsExtract pg v a second) at sound
  unfold matchedRecovery at returned
  cases h : bbsExtract pg v a second with
  | key e => simp [h] at returned
  | genRel m => simp [h] at returned
  | sig ops m A e =>
    rw [h] at sound
    cases found : firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement a.output)) m with
    | none => simp [h, found] at returned
    | some row' =>
      obtain ⟨mem, dom, vector⟩ := firstIssuedRow_some found
      cases scan : (ShakeFork.registeredSearch (profile := profile) pg v valid row'.record.publicKey a physical).1 with
      | none => simp [h, found, scan] at returned
      | some sig =>
        simp [h, found, scan] at returned
        obtain ⟨rfl,rfl⟩ := returned
        have checked : SMBitForkCandidateValid p256_order_annihilates row'.record.publicKey
            (signingTarget v.device a.output).presentedK (InnerDigestSigning.p256Representative a.inner) sig :=
          (smBitForkSearch_spec _ _ _ _ _ _ _ _).2.1 sig scan
        refine ⟨src.retained, congrArg AcceptedView.domain src.view,
          congrArg AcceptedView.signedIndex src.view, mem, ?_, vector,
          src.openings pg v ops m sound.1 sound.2.1, ?_⟩
        · rw [src.view]
          exact dom.trans src.domain
        · unfold RetainedAcceptance.SignatureFits
          rw [src.view, src.digest]
          exact ⟨checked.2, checked.1⟩

end DeviceBinding.AnonymousEnrollment

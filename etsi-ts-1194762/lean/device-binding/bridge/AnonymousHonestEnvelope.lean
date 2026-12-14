-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousHonestSourceRead
import DeviceBinding.G2FourAccept
import AnonymousIssuerDeploymentAccountability
import DeviceBinding.G9PhysicalReadback

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}


namespace HonestSource
open G2 G9
variable {k : Nat} {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable (ctx : RegisteredFrameContext base date pm)

def config : FullEnvelopeCredentialConfig :=
  ⟨L,base.scope.issuerKey,base.scope.issuerSchema,ctx.disclosed.map (fun p => p.1.val),
    (List.ofFn base.layout.layout.indexes).map Fin.val⟩

def row : List Nat := ctx.disclosed.map (fun p => p.2.val)

private theorem mapM_option_length {A B : Type} (f : A → Option B) (xs : List A) {ys : List B}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst ys
    rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    obtain ⟨b, _, hrem⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, he⟩ := Option.bind_eq_some_iff.mp hrem
    cases he
    exact congrArg (· + 1) (ih ht)

/-- Reconstruct the envelope from actual framed bytes, checking the same
header, disclosure order and raw commitment bytes as the registered holder. -/
theorem rebuild (words : BbsProofWords (L - ctx.disclosedBytes.length) N)
    (dw pw ew : Octets) (bounds : RegisteredFrameBounds ctx words dw pw ew)
    (hidden : ctx.disclosedBytes.length ≤ L) (committed : N ≤ L - ctx.disclosedBytes.length)
    (can : words.Canonical) (good : (config ctx).check = true) :
    originalSourceEnvelope base [config ctx] (ctx.presentation words dw pw ew,[row ctx]) =
      some (ctx.envelope words.commitments) := by
  have counts : ctx.disclosedBytes.length = ctx.disclosed.length := by
    symm
    have h := mapM_option_length _ _ ctx.disclosureRead
    rwa [List.length_zip, ← ctx.indexCount, min_self] at h
  let c := ctx.credentialFields words.commitments
  have parsed : fullEnvelopePresentation [config ctx] base.scope.pluginIds
      (ctx.presentation words dw pw ew) = some (ctx.raw words dw pw ew) := by
    have hc : [config ctx].map (·.disclosedIndexes.length) = base.scope.disclosureCounts := by
      simpa [config,counts] using ctx.count
    rw [fullEnvelopePresentation,hc]
    exact (ctx.canonicalBbs words bounds hidden committed can).presentationRead
  have rc : FullEnvelopeCredentialOrigin (config ctx) ⟨ctx.disclosedBytes,words.frame⟩ (row ctx) c := by
    refine ⟨good,?_,?_,rfl,rfl,rfl,?_,?_,?_,bounds.credential,?_⟩
    · simp [config,counts]
    · simp [config,row]
    · exact ⟨ctx.disclosed,rfl,rfl,ctx.disclosureOrder,rfl,
        readDisclosures_frame ctx.disclosed (base.width.trans (by decide)) ctx.disclosureOrder⟩
    · simp only [config,c,RegisteredFrameContext.credentialFields,List.flatMap_map]
    · change readBbsCommitmentBytes L ctx.disclosedBytes.length
        ((List.ofFn base.layout.layout.indexes).map Fin.val).length words.frame = _
      rw [List.length_map,List.length_ofFn,readBbsCommitmentBytes,
        readBbsProofWords_frame words hidden committed base.width can]
      exact congrArg some can.commitmentFrame
    · exact readCredentialFields_frame_of_length _ (base.width.trans_lt (by decide)) bounds.credential
  have context : base.scope.context = ctx.request.context := ctx.registration.context.symm
  unfold originalSourceEnvelope
  dsimp only
  rw [context]
  apply buildFullEnvelope_of_origins (rows := [c]) bounds.context (by simp) parsed rfl rfl
  rintro (_|i) cfg cr vs r hc hr hv he
  · have c1 := Option.some.inj hc
    have c2 := Option.some.inj hr
    have c3 := Option.some.inj hv
    have c4 := Option.some.inj he
    subst cfg cr vs r
    exact rc
  · simp at hc
end HonestSource
end DeviceBinding.AnonymousEnrollment.Search.Runtime

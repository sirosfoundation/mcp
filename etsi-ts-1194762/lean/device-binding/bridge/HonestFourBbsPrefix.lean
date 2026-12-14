-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerReaderBoundary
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


namespace HonestPrefix
def Free (c : SharedShaXmd.Cache) : Prop :=
  (∀ msg, c (b0Key msg bbsTag) = none) ∧ (∀ seed round, c (blockKey seed round bbsTag) = none)

private theorem end0 (msg dst : ByteArray) :
    (b0Key msg dst).data.toList.getLast? = some (UInt8.ofNat dst.size) := by
  simp only [b0Key, dstPrime, ByteArray.data_append, ByteArray.push, Array.toList_append,
    Array.toList_push, ← List.append_assoc, List.getLast?_concat]

private theorem endB (seed : Nat) (r : UInt8) (dst : ByteArray) :
    (blockKey seed r dst).data.toList.getLast? = some (UInt8.ofNat dst.size) := by
  simp only [blockKey, dstPrime, ByteArray.data_append, ByteArray.push, Array.toList_append,
    Array.toList_push, ← List.append_assoc, List.getLast?_concat]

theorem keep (c : SharedShaXmd.Cache) (free : Free c) (k : ByteArray) (d : BindingDigest)
    (diff : k.data.toList.getLast? ≠ some (UInt8.ofNat bbsTag.size)) :
    Free (Function.update c k (some d)) := by
  constructor
  · intro msg
    exact (Function.update_of_ne (show b0Key msg bbsTag ≠ k from fun e => diff (e ▸ end0 msg bbsTag)) _ _).trans (free.1 msg)
  · intro s r
    exact (Function.update_of_ne (show blockKey s r bbsTag ≠ k from fun e => diff (e ▸ endB s r bbsTag)) _ _).trans (free.2 s r)

theorem setup_free (last : base.scope.issuerSchema.getLast? = some 0)
    (d x y z : BindingDigest) :
    let msg := bytes (configuredDomainPayload base)
    let step := fun (c : SharedShaXmd.Cache) key word => Function.update c key (some word)
    let s := step (fun _ => none) (registeredSchemaAddress base.scope.issuerSchema) d
    let a := step s (b0Key msg issuerDomainTag) x
    let b := step a (blockKey x.val 1 issuerDomainTag) y
    Free (step b (blockKey (x.val ^^^ y.val) 2 issuerDomainTag) z) := by
  dsimp only
  apply keep
  · apply keep
    · apply keep
      · apply keep
        · exact ⟨fun _ => rfl,fun _ _ => rfl⟩
        · change (octets (registeredSchemaAddress base.scope.issuerSchema)).getLast? ≠ _
          rw [registeredSchemaAddress_tail _ last]
          decide
      · rw [end0]; decide
    · rw [endB]; decide
  · rw [endB]; decide

theorem envelope_free (c : SharedShaXmd.Cache) (free : Free c) (ctx cred : Octets) (d : BindingDigest) :
    Free (Function.update c (bytes (frameEnvelope ⟨ctx,[cred]⟩)) (some d)) := by
  constructor
  · intro msg
    have ne : b0Key msg bbsTag ≠ bytes (frameEnvelope ⟨ctx,[cred]⟩) := by
      intro eq
      have h := congrArg (fun k : ByteArray => k.data.toList.head?) eq
      simp only [b0Key,ByteArray.data_append,Array.toList_append,bytes,List.toList_toArray] at h
      change some (0 : UInt8) = some 45 at h
      cases h
    exact (Function.update_of_ne ne _ _).trans (free.1 msg)
  · intro s r
    have ne : blockKey s r bbsTag ≠ bytes (frameEnvelope ⟨ctx,[cred]⟩) := by
      intro eq
      have h := congrArg ByteArray.size eq
      rw [blockKey_size,bytes_size_octets,frameEnvelope_single_length] at h
      have size : bbsTag.size < 90 := by decide
      omega
    exact (Function.update_of_ne ne _ _).trans (free.2 s r)
end HonestPrefix
end DeviceBinding.AnonymousEnrollment.Search.Runtime

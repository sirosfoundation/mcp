-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import FourWalletPublicWire
import DeviceBinding.FourWalletEndpoint

/-! Identify the payload on every supported non-abort of the registered wallet.
The original returned cache remains attached. No change of probability space. -/
namespace DeviceBinding.AcceptedTranscript.FourWallet.Bridge
open G9 G2 G1 Socket OracleComp OracleSpec
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

variable (p : Parameters) (read : DisclosureScalarMap 6) (n : Nonce)

def Payload (z : WireObservation 4 cfg) : Prop :=
  ∀ env input, z.1 = some (env,input) →
    ∃ (words : BbsProofWords 6 6) (dp np ep : Octets),
      z = (some ((p.context read n).envelope words.commitments,
        bytes (wire words.frame dp np ep)),z.2)

theorem projection {i : Nat} (nym : BlsG1) (count : i = 4)
    (x : Option (Transcript 6 6 1 i) × MixedTable i cfg) :
    Payload p read n (wireProjection (p.context read n) nym count x) := by
  subst i
  rcases x with ⟨_ | out,cache⟩
  · intro env input h
    contradiction
  · intro env input h
    change framePublic (p.context read n) nym out = some (env,input) at h
    obtain ⟨words, dp, np, ep, he, hi⟩ := emitted p read n nym out h
    refine ⟨words, dp, np, ep, ?_⟩
    exact Prod.ext (h.trans (by rw [he,hi])) rfl

theorem wallet_payload (w : PrivateCredential 6) (z : WireObservation 4 cfg)
    (seen : z ∈ support ((p.publicData read n).wallet w)) : Payload p read n z := by
  classical
  let pub := p.publicData read n
  unfold PublicParameters.wallet holderPreparationWide holderPreparationWithBlindings at seen
  obtain ⟨r, _, step⟩ := (mem_support_bind_iff _ _ _).mp seen
  dsimp only at step
  generalize prepareCommitments _ = prepared at step
  cases prepared with
  | none =>
    change z ∈ support (pure (none, fun _ => none) : ProbComp (WireObservation 4 cfg)) at step
    rw [support_pure, Set.mem_singleton_iff] at step
    subst z
    intro env input impossible
    change (none : Option (Octets × ByteArray)) = some (env,input) at impossible
    cases impossible
  | some c =>
    let h := pub.holder w r c
    change z ∈ support (wireProjection (p.context read n) h.pseudonymStatement.nym
      ((p.context read n).deviceContext_length c _ _ _) <$>
      (registeredReal h).run (fun _ => none)) at step
    erw [support_map] at step
    obtain ⟨x, _, rfl⟩ := step
    exact projection p read n _ _ x

end DeviceBinding.AcceptedTranscript.FourWallet.Bridge

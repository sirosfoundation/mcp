-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9IndexedRequest
import DeviceBinding.FourWalletRecovery

/-! # Register the six-message wallet for a sampled issuer
The old registration is only a template. The selected issuer supplies the
public point, canonical bytes and checked domain together. The key setup
does not depend on either the template nonce or the verifier's new nonce. -/

namespace DeviceBinding.AcceptedTranscript.FourWallet.Parameters
open Socket OracleComp OracleSpec ENNReal CanonicalFourSlot G9

set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable (p : Parameters) (n : Nonce)

local notation "B" => p.base policy.readDisclosed n
local notation "Setup" => BbsEphRequest.issuerSetup B p.bp₂
local notation "Sec" => ConfiguredBbsSigningKey Setup

noncomputable def replaceIssuer (template : Parameters) (nonce : Nonce)
    (chosen : ConfiguredBbsSigningKey ((template.base policy.readDisclosed nonce).issuerSetup template.bp₂)) :
    Parameters := by
  have nonzero : chosen.scalar ≠ 0 := by
    intro hz
    exact chosen.nonidentity (by rw [hz, zero_smul]; rfl)
  exact { template with x := chosen.scalar, x_ne := nonzero, domain := chosen.domain, domainRead := chosen.domainRead }

noncomputable def requestAt (pk : ConfiguredBbsPublicKey ((p.base policy.readDisclosed n).issuerSetup p.bp₂)) :
    AnnexPresentationRequest :=
  request pk.wire n.val p.digest

theorem installed_eq (a : Sec) :
    (Indexed.install B p.bp₂ (requestAt p n) a.publicKey) = (replaceIssuer p n a).base policy.readDisclosed n ∧
    (replaceIssuer p n a).x = a.scalar ∧ (replaceIssuer p n a).domain = a.domain ∧
     (replaceIssuer p n a).pm = p.pm ∧ (replaceIssuer p n a).digest = p.digest := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  dsimp only [Indexed.install,requestAt,AnnexPresentationRequest.context,AnnexPresentationRequest.body,base,original,request,pk,replaceIssuer,
    ConfiguredBbsPublicKey.wire,ConfiguredBbsSigningKey.publicKey,BbsEphRequest.issuerSetup,issuerKey]

theorem registered_sample (a : Sec) (m : Nonce) :
    atNonce (Indexed.install B p.bp₂ (requestAt p n) a.publicKey) m.val = (replaceIssuer p n a).base policy.readDisclosed m ∧
    ((atNonce (Indexed.install B p.bp₂ (requestAt p n) a.publicKey) m.val).issuerSetup p.bp₂).provisionKey a.scalar = some a ∧
    registerAnnexRequest ((replaceIssuer p n a).base policy.readDisclosed m) ((replaceIssuer p n a).original m) =
      some ((replaceIssuer p n a).registration policy.readDisclosed m) ∧
    ((replaceIssuer p n a).original m).nonce = m.val ∧ NamesSchema ((replaceIssuer p n a).original m) encodedSchema p.digest ∧
    readBlsIssuerKey (bytes a.publicKey.wire) = some a.publicKey.point := by
  refine ⟨?_,?_,?_⟩
  · dsimp only [atNonce,Indexed.install,requestAt,AnnexPresentationRequest.context,AnnexPresentationRequest.body,base,original,request,pk,replaceIssuer,
      ConfiguredBbsPublicKey.wire,ConfiguredBbsSigningKey.publicKey,BbsEphRequest.issuerSetup,issuerKey]
  · exact (Indexed.consistent B p.bp₂ (requestAt p n) a m.val).2.2.2
  · exact (replaceIssuer p n a).registered_request policy.readDisclosed m

theorem restored : replaceIssuer p n (p.g9Key n) = p := rfl

end DeviceBinding.AcceptedTranscript.FourWallet.Parameters

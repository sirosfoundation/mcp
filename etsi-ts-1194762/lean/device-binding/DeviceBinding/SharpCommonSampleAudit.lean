-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonAuditClient

/-! The issuer key is sampled after the two request programs are fixed. Both calls use that same installation. The public program never sees the signing key or the ledger. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} [DecidableEq Address]
    (s : Scope) (R : Registration Raw) (i j : Inputs Raw) (side : Bool)

noncomputable def registeredAudit (params : Parameters) :
    OracleComp (SignerSpec Raw) (Replies × AuditPresentation) :=
  let p := R.forIssuer params.issuer
  auditClient p (s.range p) s.hash R.cyclic (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) side p

theorem registeredAudit_calls (params : Parameters) :
    IsQueryBoundP (registeredAudit s R i j side params) (fun t => t.isRight = true) 2 :=
  audit_calls (R.forIssuer params.issuer) _ _ R.cyclic _ _ _ _ _

noncomputable def sampleAudit : ProbComp (AuditView Raw) := do
  let k ← keys
  let p := R.parameters k
  (fun z => keepView p (s.range p) s.hash k (R.policy p) z.1.1 z.2 z.1.2) <$>
    (simulateQ (signer p k (R.policy p)) (registeredAudit s R i j side p)).run []

noncomputable def auditAtKey (k : BLSScalarˣ) : ProbComp (AuditView Raw) :=
  let p := R.parameters k
  auditReal p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) side

theorem sampleAudit_law :
    sampleAudit s R i j side = keys >>= auditAtKey s R i j side := rfl

end DeviceBinding.SharpDate.Honest.Online.Common

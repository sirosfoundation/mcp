-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecFrame
import DeviceBinding.SharpVecReplaySetting

/-! Two replies for one keyed credential. The construction below does
not consume a DATE reply or the private issuer key. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
local notation "V" => setting p n hash

abbrev CredentialEvidence (L N : ℕ) :=
  Credential.BbsSharp.HolderProof BLSScalar × Proof BLSScalar L N

def credentialRead (o : Packet L N D) (c : CredentialEvidence L N) : (scheme p).Result :=
  reader (front p n hash o.points o.disclosed).statement o.validity c.2 o.holder c.1

def credentialPair (o : Packet L N D) (c : CredentialEvidence L N) : Prop :=
  let s := (front p n hash o.points o.disclosed).statement
  (holderCompact s).TranscriptPair s o.holder c.1 ∧
  (compact s).TranscriptPair s o.validity c.2

theorem firstTwo (z : Decor L N D) (a : Proofs L N 0) (b : Proofs L N 1)
    (ha : CompatPair ((V).fs 0) (slots 0) ((V).stmt 0 z) ((V).proof 0 z) a)
    (hb : CompatPair ((V).fs 1) (slots 1) ((V).stmt 1 z) ((V).proof 1 z) b) :
    credentialPair p n hash z.1 (a.1,b.1) := by
  let f := front p n hash z.1.points z.1.disclosed
  have h := compactScalarWordFS_transcriptPair holderFS f (z.1.holder,z.2 0) a ha
  have v := compactScalarWordFS_transcriptPair validityFS f (z.1.validity,z.2 1) b hb
  exact ⟨⟨h.1,h.2.1,h.2.2.1,fun e => h.2.2.2 (congrArg ZMod.val e)⟩,
    ⟨v.1,v.2.1,v.2.2.1,fun e => v.2.2.2 (congrArg ZMod.val e)⟩⟩

theorem factor (z : Decor L N D) (b : ∀ i, Proofs L N i)
    (ok : CompatPairs (V) slots z b) :
    credentialPair p n hash z.1 ((b 0).1,(b 1).1) ∧
    credentialRead p n hash z.1 ((b 0).1,(b 1).1) = core p n hash z.1 (siblings b) ∧
    (p.date.fs p.bases.pg).TranscriptPair (front p n hash z.1.points z.1.disclosed).dateView
      z.1.date (b 2).1 :=
  ⟨firstTwo p n hash z _ _ (ok 0) (ok 1),rfl,(native p n hash z b ok).datePair⟩

end DeviceBinding.SharpVec.Replay

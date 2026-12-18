-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateSwap
import DeviceBinding.SharpDateNativeTest
import DeviceBinding.SharpKeyedFrame

/-! DATE reads the commitment and range. The credential-specific digest
and nonce still enter the challenge address. The claims below either
fix the supplied proofs or use two compatible calls for each wallet.
No equality of address distributions is required. -/

namespace DeviceBinding.SharpDate.ReaderReuse
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Result := (List (BLSScalar × BLSScalar) × (Nat × BLSScalar)) ⊕
  (BLSScalar × BLSScalar)

/-- Even the failure branch agrees. The verifier comparison uses the
same supplied challenge, without equating the lookup addresses. -/
theorem native (d : Request) (pg : PedGens BlsG1) (s t : DateRangePortStatement)
    (same : s.commitment = t.commitment) (a b : DateProof) :
    d.extract pg s a b = d.extract pg t a b ∧
    ((d.fs pg).TranscriptPair s a b ↔ (d.fs pg).TranscriptPair t a b) ∧
    ∀ c : FieldWord, (d.fs pg).accepts s a (bbsScalarView c) =
      (d.fs pg).accepts t a (bbsScalarView c) := by
  obtain ⟨C,ds,ns⟩ := s
  obtain ⟨D,dt,nt⟩ := t
  change C = D at same
  subst D
  exact ⟨rfl,Iff.rfl,fun _ => rfl⟩

abbrev Replies := ByteArray → FieldWord

def readCall (a : Call) (f g : Replies) : Result :=
  a.d.extract a.pg a.statement (a.prove f) (a.prove g)

def Ready (a : Call) (f g : Replies) : Prop :=
  Opens a.pg a.statement.commitment a.opening ∧
  a.d.lo ≤ a.opening.1.val ∧ a.opening.1.val ≤ a.d.hi ∧
  scalarAnswer (f a.key) ≠ scalarAnswer (g a.key)

theorem ready_read (a : Call) (f g : Replies) (ok : Ready a f g) :
    (a.d.fs a.pg).TranscriptPair a.statement (a.prove f) (a.prove g) ∧
    readCall a f g = .inl ([a.opening],(a.opening.1.val,a.opening.2)) :=
  honest_reader a.d a.pg a.statement a.cyclic a.opening a.tape (f a.key) (g a.key)
    ok.2.2.2 ok.1 ok.2.1 ok.2.2.1

/-- Arbitrary tapes and replies across cores. The pair within each
individual call uses one tape and two distinct effective challenges. -/
theorem common_opening (a b : Call) (f g h k : Replies)
    (left : Ready a f g) (right : Ready b h k) (same : a.opening = b.opening) :
    readCall a f g = readCall b h k := by
  rw [(ready_read a f g left).2,(ready_read b h k right).2,same]

section Applications
variable {L M D U : ℕ} {Msg Raw GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    {b : BbsDate.Config L 1 Msg} (a : b.Prepared U)
    (c : PSDate.Config M 1 D Raw) (u : PSDate.Holder M Raw)
    (n : PluginNonce) (dig : BindingDigest) (v : c.Tape)
    (cyc : Function.Bijective (fun z : BLSScalar => z • c.pg.Y1))
    (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (t : Coins) (rho : BLSScalar) (tape : Tape d)

theorem bbs [DecidableEq GT] (B B' : BbsDate.Addresses → FieldWord)
    (x y : BbsDate.Decorated (BbsDate.Packet L 1 Msg))
    (hx : a.wallet B = some x) (hy : a.wallet B' = some y) :
    (b.plugin e).extract (b.dateView x.1) x.1.dateProof y.1.dateProof =
      readCall (bbsDriver a B).call (fun k => B (1,k)) (fun k => B' (1,k)) := by
  obtain ⟨view,first,_⟩ := bbs_call a B x hx
  have second := (bbs_call a B' y hy).2.1
  change b.date.extract b.pg (b.dateView x.1) x.1.dateProof y.1.dateProof = _
  rw [view,first,second]
  rfl

theorem ps (P P' : PSDate.Address GT M 1 D → FieldWord) :
    let x := (c.wallet u n dig v e cyc P).1
    let y := (c.wallet u n dig v e cyc P').1
    c.plugin.extract (c.dateView x) x.dateProof y.dateProof =
      readCall (psDriver e c u n dig v cyc P).call (P ∘ Sum.inr) (P' ∘ Sum.inr) := rfl

theorem sharp (H H' : Address → FieldWord) (s : Replay.Siblings)
    (actual : s.date = (wallet p d n hash H' cyclic w t rho tape).date) :
    Keyed.plugin p d n hash (wallet p d n hash H cyclic w t rho tape) s 0 =
      readCall (sharpDriver p d n hash H cyclic w t rho tape).call
        (H ∘ Address.date) (H' ∘ Address.date) := by
  unfold Keyed.plugin
  rw [actual]
  rfl

end Applications
end DeviceBinding.SharpDate.ReaderReuse

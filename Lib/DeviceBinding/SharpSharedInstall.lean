-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSharedDate
import DeviceBinding.DateSelectedPS

/-! All three installations supply their own authentication proof
and the native pair from the same packet. No equal challenges across
credential methods are required. No signing log enters these readers. -/

namespace DeviceBinding.DateComparison.Native
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Socket.Credential
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false

variable {L N D : ℕ} {Msg GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

section Bbs
open BbsDate
variable [DecidableEq GT] (b : BbsDate.Config L N Msg)
    {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey b.setup)
    (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (nd : ∀ a, e a b.setup.bp2 = 0 → a = 0)

local notation "V" => b.ports e
local notation "S" => setting V b.check
local notation "X" => BbsDate.socket V b.check b.pg (b.bbs e sample key sign nd) (b.plugin e)
local notation "Disc" => (fun z : Decorated (Packet L N Msg) => Packet.disclosed (Prod.fst z))
local notation "Y" => Bbs.adapter X b.encode b.admits Disc

theorem onBbs (k : K) (o : Decorated (Packet L N Msg)) (π : ∀ i, ScalarProofs V i)
    (ok : (S).ok o = true) (issuer : b.issuer = (key k).publicKey)
    (nz : b.pg.Y1 ≠ 0) (pairs : CompatPairs S (Y).slots o π) :
    Outcome b.date (b.dateView o.1) (Y).frame k o (b.indexes b.date.position)
      ((Y).core o (π 0)) ((Y).read o π 0) := by
  have auth := b.sound e sample key sign nd
  exact at_signed_position b.date (b.dateView o.1) o.1.dateProof (π 1).1
    (Y).frame k o _ _ ⟨issuer,auth.domain o ok⟩ (auth.core k o _ ok issuer (pairs 0))
    (by change (List.ofFn b.indexes)[b.date.position.val]? = _
        simp [b.date.position.isLt])
    (by change (List.ofFn o.1.statement.fields.commitments)[b.date.position.val]? = _
        simp [b.date.position.isLt,BbsDate.Config.dateView])
    nz (compactScalarWordFS_transcriptPair (b.date.fs b.pg) (b.dateView o.1)
      (o.1.dateProof,o.2 1) (π 1) (pairs 1))

end Bbs

section Ps
variable (c : PSDate.Config L N D Msg) (ctx : PS.Public BlsG2 L → Octets)
local notation "X" => ByIssuer.pair c ctx e
local notation "S" => ByIssuer.setting c ctx e

theorem onPs (k : PS.Secret BLSScalar L)
    (o : BbsDate.Decorated (PSDate.Packet L N D Msg)) (π : ∀ i, PSDate.Proofs L N i)
    (ok : (S).ok o = true) (issuer : o.1.issuer = PS.publicKey c.base k)
    (nz : c.pg.Y1 ≠ 0) (pairs : CompatPairs S (X).slots o π) :
    Outcome c.date (c.dateView o.1) (X).frame k o (c.pos c.date.position)
      ((X).core o (π 0)) ((X).read o π 0) := by
  have auth := ByIssuer.sound c ctx e
  exact at_signed_position c.date (c.dateView o.1) o.1.dateProof (π 1).1
    (X).frame k o _ _ ⟨issuer,auth.domain o ok⟩ (auth.core k o _ ok issuer (pairs 0))
    (by change (List.ofFn c.pos)[c.date.position.val]? = _
        simp [c.date.position.isLt])
    (by change (List.ofFn o.1.commitments)[c.date.position.val]? = _
        simp [c.date.position.isLt,PSDate.Config.dateView])
    nz (compactScalarWordFS_transcriptPair (c.date.fs c.pg) (c.dateView o.1)
      (o.1.dateProof,o.2 1) (π 1) (pairs 1))

end Ps

section Keyed
open SharpVec
variable (p : SharpVec.Config L N D) (n : PluginNonce) (hash : Digest L N D)

theorem onSharp (k : BLSScalar) (o : Packet L N D) (s : Siblings L N)
    (H : Address L N D → FieldWord) (ok : verify p n hash H k o = true)
    (nz : p.bases.pg.Y1 ≠ 0) (pairs : SharpVec.Native p n hash o s) :
    Outcome p.date (front p n hash o.points o.disclosed).dateView (frame p n hash)
      k o (p.layout.pos p.date.position) (core p n hash o s) (plugin p n hash o s 0) := by
  obtain ⟨bound,auth,_⟩ := installation p n hash o s H k ok pairs
  exact at_signed_position p.date _ o.date s.date (frame p n hash) k o _ _ bound auth
    (by change (List.ofFn p.layout.pos)[p.date.position.val]? = _
        simp [p.date.position.isLt])
    (by change (List.ofFn o.points.commitments)[p.date.position.val]? = _
        simp [p.date.position.isLt,Front.dateView,front])
    nz pairs.datePair

end Keyed
end DeviceBinding.DateComparison.Native

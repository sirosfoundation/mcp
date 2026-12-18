-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateReaderReuse

/-! Three genuine honest DATE readers. Each wallet has its own tape,
statement and two reply functions. BBS has to return on both calls.
PS validity and keyed BBS# eligibility are checked separately. Equality
of openings is the only link between wallets. No equality of addresses,
digests or replies is used. -/

namespace DeviceBinding.SharpDate.ReaderReuse
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- The two proof fields of the actual packets, and the actual reader
output, at the common opening. The statement includes the digest and
nonce local to this pair. -/
structure Returned (a : Call) (f g : Replies) (s t : DateRangePortStatement)
    (x y : DateProof) (actual : Result) (z : BLSScalar × BLSScalar) : Prop where
  ready : Ready a f g
  original : s = a.statement
  sibling : t = a.statement
  pair : (a.d.fs a.pg).TranscriptPair s x y
  opening : a.opening = z
  recovered : actual = .inl ([z],(z.1.val,z.2))

private theorem returned (a : Call) (f g : Replies) (s t : DateRangePortStatement)
    (x y : DateProof) (actual : Result) (z : BLSScalar × BLSScalar)
    (ok : Ready a f g) (hs : s = a.statement) (ht : t = a.statement)
    (hx : x = a.prove f) (hy : y = a.prove g) (value : actual = readCall a f g)
    (same : a.opening = z) : Returned a f g s t x y actual z := by
  obtain ⟨pair,read⟩ := ready_read a f g ok
  refine ⟨ok,hs,ht,?_,same,?_⟩
  · rw [hs,hx,hy]
    exact pair
  · rw [value,read,same]

variable {L M D U : ℕ} {Msg Raw GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    {b : BbsDate.Config L 1 Msg} (a : b.Prepared U)
    (B B' : BbsDate.Addresses → FieldWord)
    (x y : BbsDate.Decorated (BbsDate.Packet L 1 Msg))
    (c : PSDate.Config M 1 D Raw) (u : PSDate.Holder M Raw)
    (m : PluginNonce) (dig : BindingDigest) (v : c.Tape)
    (cyc : Function.Bijective (fun z : BLSScalar => z • c.pg.Y1))
    (P P' : PSDate.Address GT M 1 D → FieldWord)
    (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (t : Coins) (rho : BLSScalar) (tape : Tape d)
    (H H' : Address → FieldWord) (s : Replay.Siblings) (issuer : BLSScalar)
    (z : BLSScalar × BLSScalar)

local notation "BC" => Driver.call (bbsDriver a B)
local notation "PC" => Driver.call (psDriver e c u m dig v cyc P)
local notation "SC" => Driver.call (sharpDriver p d n hash H cyclic w t rho tape)
local notation "X" => c.wallet u m dig v e cyc P
local notation "Y" => c.wallet u m dig v e cyc P'
local notation "O" => wallet p d n hash H cyclic w t rho tape
local notation "S" => wallet p d n hash H' cyclic w t rho tape
local notation "BF" => BbsDate.setting (b.ports e) b.check
local notation "PF" => c.setting e
local notation "BO" => (fun k => B (1,k))
local notation "BO₂" => (fun k => B' (1,k))
local notation "PO" => (P ∘ Sum.inr)
local notation "PO₂" => (P' ∘ Sum.inr)
local notation "SO" => (H ∘ Address.date)
local notation "SO₂" => (H' ∘ Address.date)

def Split (a : Call) (f g : Replies) : Prop :=
  scalarAnswer (f a.key) ≠ scalarAnswer (g a.key)

theorem bbs_ready (split : Split BC BO BO₂) : Ready BC BO BO₂ :=
  ⟨a.atIndex.2,a.lower,a.upper,split⟩

theorem ps_ready (ok : c.Valid u e) (split : Split PC PO PO₂) : Ready PC PO PO₂ :=
  ⟨rfl,ok.lower,ok.upper,split⟩

theorem sharp_ready (ok : Eligible p d w t rho issuer) (split : Split SC SO SO₂) :
    Ready SC SO SO₂ :=
  ⟨rfl,ok.lower,ok.upper,split⟩

variable [DecidableEq GT]

def BbsReading : Prop :=
  (BF).accepts x (fun i => B ((BF).hashOf i x)) = true ∧
  (BF).accepts y (fun i => B' ((BF).hashOf i y)) = true ∧
  Returned BC BO BO₂ (b.dateView x.1) (b.dateView y.1) x.1.dateProof y.1.dateProof
    ((b.plugin e).extract (b.dateView x.1) x.1.dateProof y.1.dateProof) z

def PsReading : Prop :=
  (PF).accepts X (fun i => P ((PF).hashOf i X)) = true ∧
  (PF).accepts Y (fun i => P' ((PF).hashOf i Y)) = true ∧
  Returned PC PO PO₂ (c.dateView (X).1) (c.dateView (Y).1)
    (X).1.dateProof (Y).1.dateProof
    (c.plugin.extract (c.dateView (X).1) (X).1.dateProof (Y).1.dateProof) z

def SharpReading : Prop :=
  verify p d n hash H issuer O = true ∧
  verify p d n hash H' issuer S = true ∧
  Returned SC SO SO₂ (front p d n hash (O).points).dateView
    (front p d n hash (S).points).dateView (O).date s.date
    (Keyed.plugin p d n hash O s 0) z

/-- The three original reader paths return the same successful branch
and exactly the same message and blinding, while the paired DATE proofs
are independently checked in the local context of each wallet. Only
the DATE component of the supplied BBS# siblings is used here. -/
theorem three_readers
    (left : a.wallet B = some x) (right : a.wallet B' = some y)
    (issued : c.Valid u e) (eligible : Eligible p d w t rho issuer)
    (actual : s.date = (S).date)
    (bbsSplit : Split BC BO BO₂) (psSplit : Split PC PO PO₂) (sharpSplit : Split SC SO SO₂)
    (bbsSame : a.opening = (w.value,rho)) (psSame : c.openingAtDate u v = (w.value,rho)) :
    BbsReading e a B B' x y (w.value,rho) ∧
    PsReading e c u m dig v cyc P P' (w.value,rho) ∧
    SharpReading p d n hash cyclic w t rho tape H H' s issuer (w.value,rho) := by
  refine ⟨⟨a.complete e B x left,a.complete e B' y right,?_⟩,
    ⟨c.complete u m dig v e cyc issued P,c.complete u m dig v e cyc issued P',?_⟩,
    ⟨complete p d n hash H cyclic w t rho tape issuer eligible,
      complete p d n hash H' cyclic w t rho tape issuer eligible,?_⟩⟩
  · obtain ⟨sx,px,_⟩ := bbs_call a B x left
    obtain ⟨sy,py,_⟩ := bbs_call a B' y right
    exact returned BC BO BO₂ _ _ _ _ _ _ (bbs_ready a B B' bbsSplit) sx sy px py
      (bbs e a B B' x y left right) bbsSame
  · exact returned PC PO PO₂ _ _ _ _ _ _ (ps_ready e c u m dig v cyc P P' issued psSplit)
      rfl rfl rfl rfl (ps e c u m dig v cyc P P') psSame
  · exact returned SC SO SO₂ _ _ _ _ _ _
      (sharp_ready p d n hash cyclic w t rho tape H H' issuer eligible sharpSplit)
      rfl rfl rfl actual (sharp n p d hash cyclic w t rho tape H H' s actual) rfl

end DeviceBinding.SharpDate.ReaderReuse

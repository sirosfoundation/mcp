-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateAttribution
import DeviceBinding.PSDateOriginal

/-! # Dispatch the existing two-slot PS setting on the public issuer

The registered function from issuer keys to contexts is fixed before
sampling the key. For every packet, including a rejected one, each hash
address and verifier decision is exactly the one at that packet's public
key. The game still checks this key against the sampled issuer.
The mechanism does not supply the signing key to any client.
No extra digest check has been added to the acceptance predicate. -/

namespace DeviceBinding.DateComparison.ByIssuer
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT Nonce : Type}
  (C : PSDate.Config L N D Msg) (context : PS.Public BlsG2 L → Octets)
  [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def install (pk : PS.Public BlsG2 L) : PSDate.Config L N D Msg :=
  {C with context := context pk}

local notation "Output" => PSDate.Packet L N D Msg
local notation "Decor" => BbsDate.Decorated Output
local notation "Addr" => PSDate.Address GT L N D

noncomputable def setting : StarSetting 2 (PSDate.Statements L N D) (PSDate.Proofs L N)
    (C.Firsts GT) Addr FieldWord Decor :=
  {C.setting e with
    stmt := fun i o => ((install C context o.1.issuer).setting e).stmt i o}

local notation "V" => setting C context e

theorem hash (o : Decor) (i : Fin 2) :
    (V).hashOf i o = ((install C context o.1.issuer).setting e).hashOf i o := rfl

theorem accepts (o : Decor) (answers : Fin 2 → FieldWord) :
    (V).accepts o answers =
      ((install C context o.1.issuer).setting e).accepts o answers := rfl

theorem mult : HashMult V 1 := by
  intro addr
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o,hi⟩ j ⟨v,hj⟩
  have E := hi.trans hj.symm
  fin_cases i <;> fin_cases j <;> first | rfl | cases E

noncomputable def pair : Pair (PS.scheme e C.base L) BlsG1 Msg V where
  frame := (C.pair e).frame
  slots := (C.pair e).slots
  core := (C.pair e).core
  plugin := (C.pair e).plugin

local notation "X" => pair C context e

theorem sound : (X).Sound := by
  refine ⟨(C.sound e).domain,(C.sound e).wired,?_,?_,(C.sound e).issuance⟩
  · intro k o π
    exact ((install C context o.1.issuer).sound e).core k o π
  · intro p o π
    exact ((install C context o.1.issuer).sound e).plugins p o π

noncomputable def slot : Slot X (C.relation e) :=
  let u := psSlot e C
  ⟨u.index,u.point,u.packed,u.lo,u.hi,u.selected,u.wired,u.range⟩

variable (encode : Nonce → Octets)

theorem key_of_accept {z} (h : (X).Accepted (PSDate.Config.binds encode) z) :
    z.2.2.2.1.1.issuer = PS.publicKey C.base z.1 ∧
    ((install C context (PS.publicKey C.base z.1)).setting e).accepts z.2.2.2.1 z.2.2.2.2 =
      true ∧ z.2.2.2.1.1.nonce.val = encode z.2.2.1 := by
  have pk : z.2.2.2.1.1.issuer = PS.publicKey C.base z.1 := h.2.1
  refine ⟨pk,?_,((install C context z.2.2.2.1.1.issuer).nonce e encode _ _).mp h.2.2⟩
  rw [← pk,← accepts]
  exact h.1

variable [SampleableType Nonce] [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg]
    [DecidableEq (PSDate.Address GT L N D)]
    (base : {b : BlsG1 // b ≠ 0})
    (A : UnfAdv (PSDate.Address GT L N D) FieldWord BlsG1 BlsG1 Msg Nonce
      (BbsDate.Decorated (PSDate.Packet L N D Msg)) (PS.Public BlsG2 L) L)

theorem recovery (q₁ q₂ s : ℕ) (inj : Function.Injective encode)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (slot C context e).Guarantee (C.signer e base) A q₁ q₂ (PSDate.Config.binds encode) :=
  (slot C context e).recover _ A q₁ q₂ s _ (C.implements e) (C.shape e)
    (PSDate.Config.oneNonce encode inj) (mult C context e)
    (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩) (sound C context e) hs
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))

end DeviceBinding.DateComparison.ByIssuer

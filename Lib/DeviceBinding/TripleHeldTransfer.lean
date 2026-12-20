-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.HeldPsSetup
import DeviceBinding.TripleHeldCall

/-! # Held PS privacy by transfer from BBS for overlapping DATE and PM

Choose the public simulation rule before the hidden record. No new
issuance occurs in the adaptive history. Only the auxiliary BBS proof
uses an issuer-related pair, and only its comparison cache starts empty.
-/

namespace DeviceBinding.TripleProfile.Swap.Held
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
open DateComparison.Six (Record VectorKey config)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {GT S : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    [DecidableEq (PSDatePm.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

variable (rounds : HeldPs.Plan S (PSDatePm.Address GT 6 2 1) (Delivery GT))
    (s : VectorKey → S) (initial : HeldPs.Start (PSDatePm.Address GT 6 2 1))
    (pub : Public) (shown : BLSScalar) (nym : BlsG1)

noncomputable def publicSession :
    ProbComp (Session.Held.Transcript VectorKey S (PSDatePm.Address GT 6 2 1) FieldWord Nonce (Delivery GT)) :=
  Session.Held.simulated (fun (pk : VectorKey) (i : Nonce) (t : PTable GT) => ideal i e base t pub shown nym pk)
    rounds s initial pub.keys

variable (p : Parameters) (M : Record) (prior : HeldPs.Cover (PSDatePm.Address GT 6 2 1))

noncomputable def actualSession :
    ProbComp (Session.Held.Transcript VectorKey S (PSDatePm.Address GT 6 2 1) FieldWord Nonce (Delivery GT)) :=
  HeldPs.run (config p) M e base
    (fun (w : HeldPs.Owner) (i : Nonce) (t : PTable GT) => holder p i e t w) rounds s initial

def Covered : Prop :=
  HeldPs.OnReal (config p) M base
    (fun (w : HeldPs.Owner) (i : Nonce) (t : PTable GT) => holder p i e t w)
    (fun pk i t => Covers p i t pk) rounds s initial prior

/-- The expected sum is over real histories, including verifier readback.
The cover for a call precedes its new commitments and digest. -/
theorem adaptive
    (gen : Function.Surjective fun a : BLSScalar => a • base.val) :
    ∀ M : Record, M 0 = shown → visibleNym p M = nym → (DatePm.Ordered.ps p).Ready M →
      Bm p.gen p.domain M ≠ 0 → Covered e base rounds s initial p M prior →
      Session.tv (actualSession e base rounds s initial p M)
        (publicSession e base rounds s initial (published p) shown nym) ≤
      Session.average (actualSession e base rounds s initial p M)
        (Session.Held.cost (HeldPs.price prior)) := by
  intro M h hy ready num path
  subst shown
  subst nym
  refine HeldPs.compare (config p) M e base
    (fun (w : HeldPs.Owner) (i : Nonce) (t : PTable GT) => holder p i e t w)
    (fun pk i t => ideal i e base t (published p) (M 0) (visibleNym p M) pk)
    (fun pk i t => Covers p i t pk) rounds s initial prior ?_ path
  intro k u i t f pk h
  exact fixed_report p M i e base t k u gen ready num f h

end DeviceBinding.TripleProfile.Swap.Held

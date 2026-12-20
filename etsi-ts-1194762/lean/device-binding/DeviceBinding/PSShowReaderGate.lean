-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowGate
import Socket.Credential.EntitledCut

/-! # One honest show before the final verifier nonce

A feasibility check for the six-value PS application. Retain the joint
state for comparison. Give the observer the packet or refusal and the
public decision only. A candidate-only report can be sent to the ordinary
issuer challenger. No final presentation success is assumed.
-/

namespace DeviceBinding.HonestShowGate
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Decor := PSDatePm.Family.Decorated 2 (PSDatePm.Packet 6 2 1 2 BLSScalar)
abbrev Adv (GT N : Type) := UnfAdv (Address GT) FieldWord BlsG1 BlsG1 BLSScalar N Decor VectorKey 6
abbrev Notice := Option Decor × Option Bool
abbrev Candidate := Option (Record × PS.Signature BlsG1)
abbrev Trail (GT N S : Type) := S × PTable GT × Nonce × Snapshot GT × S × N × ℕ × Candidate

def candidate {GT N S : Type} (z : Trail GT N S) : Candidate := z.2.2.2.2.2.2.2

variable {GT N W : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT)]
    [SampleableType N]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (A : Adv GT N) (q₂ : ℕ)
    (ask : VectorKey → A.St → Nonce)
    (update : VectorKey → A.St → Nonce → Notice → A.St)
    (report : Trail GT N A.St → W)
    (C : Installed) (ctx : VectorKey → Octets)
    (pub : Public) (shown : BLSScalar) (nym : BlsG1)

local notation "X" => TripleAttribution.ByIssuer.pair C ctx e
local notation "V" => TripleAttribution.ByIssuer.setting C ctx e

noncomputable def resume (pk : VectorKey) (st : A.St) (t : PTable GT) (i : Nonce) (z : Snapshot GT) :
    ProbComp W := do
  let next := update pk st i (z.1.1.1,z.1.2)
  let n ← $ᵗ N
  let r ← FirstAccepting.extract V (X).slots q₂ (phase2Prover A next z.2 n)
  pure (report (st,t,i,z,next,n,r.2,(X).authOut r.1))

noncomputable def model (pk : VectorKey) (st : A.St) (t : PTable GT) : ProbComp W :=
  let i := ask pk st
  auxiliary e base pub shown nym pk i t >>= resume e A q₂ update report C ctx pk st t i

noncomputable def client (pk : VectorKey) :
    OracleComp (unifSpec + Issuance.Send BLSScalar BlsG1 BlsG1 6) W :=
  (X).cutClient A (model e base A q₂ ask update report C ctx pub shown nym) pk

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)

include hs in
theorem client_calls (pk : VectorKey) :
    IsQueryBoundP (client e base A q₂ ask update report C ctx pub shown nym pk)
      (fun q => q.isRight = true) s :=
  (X).cut_calls A _ s hs pk

variable (p : Parameters) (M : Record)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "J" => PSDate.Config.signer (config p) e base

omit [DecidableEq (Address GT)] in
theorem same_vector : (U).frame.enc ∘ M = M := rfl

noncomputable def actual (k : Key) (st : A.St) (t : PTable GT) : ProbComp W :=
  let pk := PS.publicKey p.bp₂ k
  let i := ask pk st
  live e base p M k i t >>= resume e A q₂ update report P R pk st t i

noncomputable def game : ProbComp (Key × W × List Record) := do
  let (k,st,t,log) ← (U).onlineStart J A
  (fun z => (k,z,log.map fun m => (U).frame.enc ∘ m)) <$>
    actual e base A q₂ ask update report p M k st t

noncomputable def allowance :=
  Session.average ((U).onlineStart J A) fun z =>
    let pk := PS.publicKey p.bp₂ z.1
    price p pk (ask pk z.2.1) z.2.2.1

include hs in
theorem checkpoint (ready : (P).Ready M)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Session.tv (game e base A q₂ ask update report p M)
      (Pair.onlineTrial J (client e base A q₂ ask update report P R
        (published p) (M 0) (visibleNym p M))) ≤ allowance e base A ask p := by
  refine (U).cut_distance J A
    (model e base A q₂ ask update report P R (published p) (M 0) (visibleNym p M)) s hs
    (actual e base A q₂ ask update report p M) q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun pk st t => price p pk (ask pk st) t) ?_
  intro k st t size
  let pk := PS.publicKey p.bp₂ k
  exact (Session.postprocess _ _ (resume e A q₂ update report P R pk st t (ask pk st))).trans
    (no_signature_input e base p M k (ask pk st) t ready gen q₁ size)

end DeviceBinding.HonestShowGate

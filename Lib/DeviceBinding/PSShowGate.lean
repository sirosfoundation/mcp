-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.TripleHeldFinite
import DeviceBinding.TripleSelected

/-! # C1 checkpoint: one pre-challenge honest call on a live PS table

Fix one honest record, the ordered six-value installation, and the actual
sampled issuer. Only admissible records that meet the wallet hypotheses
are covered. Use the direct PS comparison in this separate question.
-/

namespace DeviceBinding.HonestShowGate
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev Address (GT : Type) := PSDatePm.Address GT 6 2 1
abbrev Snapshot (GT : Type) := Held.Delivery GT × PTable GT
abbrev Key := PS.Secret BLSScalar 6

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (p : Parameters) (M : Record) (k : Key) (i : Nonce) (t : PTable GT)
local notation "C" => config p
local notation "J" => PSDate.Config.signer C e base
local notation "K" => PS.publicKey p.bp₂ k
local notation "W" => PSDate.Config.issuedHolder C base M k
local notation "Y" => visibleNym p M

/-- A real honest call, separate from the preceding entitled prefix.
The issuer processes an actual message request and records the result. -/
noncomputable def enroll (log : List Record) :
    ProbComp (HeldPs.Owner × PTable GT × List Record) := do
  let (r,t',rows) ← (J).onlinePhase k (C).encode (C).admits
    (.inr M) (t,log)
  pure (⟨K,M,r.getD (0,0)⟩,t',rows)

theorem enrolled (ready : (DatePm.Ordered.ps p).Ready M) (log : List Record) :
    enroll e base p M k t log =
    (do let u ← (J).draw k
        pure (W u,t,M :: log)) := by
  have ha : (C).admits M := ready.admits
  simp only [enroll,FreshSigner.onlinePhase,ite_eq_left ha,bind_assoc,pure_bind]
  rfl

noncomputable def live : ProbComp (Snapshot GT) := do
  let (w,t',_) ← enroll e base p M k t []
  Held.holder p i e t' w

/-- Only the public configuration, disclosed value, pseudonym and issuer
key are needed. Re-run the actual verifier and retain both tables. -/
noncomputable def auxiliary (pub : Public) (shown : BLSScalar) (nym : BlsG1) (pk : VectorKey)
    (i : Nonce) (t : PTable GT) : ProbComp (Snapshot GT) :=
  let X := pub.choose pk
  let q := DateComparison.Six.pluginNonce i
  let d := pub.digestAt shown nym X.context q
  Held.deliver <$> (X.boundAfter e d (pub.cyclic pk) base.val t ⟨pk,fun _ => shown,q,nym⟩ >>=
    save e X pk i)

noncomputable def price (pk : VectorKey) (i : Nonce) (t : PTable GT) : ℝ≥0∞ :=
  ((Held.relevant p pk i t).card : ℝ≥0∞) / blsOrder

theorem single (ready : (DatePm.Ordered.ps p).Ready M)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (n : ℕ) (size : CacheSize t n) (u : BLSScalarˣ) :
    Session.tv (Held.holder p i e t (W u))
      (auxiliary e base (published p) (M 0) Y K i t) ≤ price p K i t := by
  let X := right p K
  let w := W u
  let q := pluginNonce p i
  let d := digest p (M 0) Y X.context q
  have cover : ∀ a, X.Covers t q a (Held.relevant p K i t) := by
    intro a x mem seen
    classical
    unfold Held.relevant
    exact Finset.mem_filter.mpr ⟨(Session.Held.mem_occupied size x).mpr seen,a,mem⟩
  have ok : X.Valid e w := (fresh p M e base k u ready).2.2.1
  have hy : X.nym w = Y := (fresh p M e base k u ready).2.2.2
  have near := X.bound_prior e w q d p.cyclic base.val t gen ok cover
  unfold PSDatePm.Config.publish at near
  rw [hy] at near
  change Session.tv (Held.deliver <$> (X.boundRead e w q
    (digest p (M 0) (X.nym w) X.context q) p.cyclic t >>= save e X K i)) _ ≤ _
  rw [hy]
  exact (DateComparison.keep_cost _ _ Held.deliver).trans
    ((Session.postprocess _ _ (save e X K i)).trans near)

theorem no_signature_input (ready : (DatePm.Ordered.ps p).Ready M)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (n : ℕ) (size : CacheSize t n) :
    Session.tv (live e base p M k i t)
      (auxiliary e base (published p) (M 0) Y K i t) ≤ price p K i t := by
  rw [live,enrolled e base p M k t ready,bind_assoc]
  simp only [pure_bind]
  let sim := auxiliary e base (published p) (M 0) Y K i t
  let : MeasurableSpace (Snapshot GT) := ⊤
  have erase : (do let _ ← (J).draw k
                   sim) =ᵈ sim := EvalDistEq.bind_const _ _
  rw [Session.tv,measureETVDist_congr EvalDistEq.rfl erase.symm]
  exact DateComparison.mix_cost _ _ _ _ fun u => single e base p M k i t ready gen n size u

end DeviceBinding.HonestShowGate

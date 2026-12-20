-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.HeldCover
import DeviceBinding.TripleHeldTransfer

/-! # A concrete prior cover for DATE and PM

The table starts finitely occupied and the observer makes bounded reads.
Count each relevant occupied address once, before the next commitments.
The actual verifier replays the wallet replies on all supported outcomes.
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

variable (p : Parameters)

noncomputable def relevant : HeldPs.Cover (PSDatePm.Address GT 6 2 1) := by
  classical
  exact fun pk i t => (Session.Held.occupied t).filter fun a =>
    ∃ d, (right p pk).InScope (pluginNonce p i) d a

omit [DecidableEq GT] in
theorem state (i : Nonce) (t : PTable GT) (w : HeldPs.Owner)
    (ok : (right p w.key).Valid e w)
    {z} (hz : z ∈ support (holder p i e t w)) :
    (∀ a b, t a = some b → z.2 a = some b) ∧
    z.1.1.2 = z.2 ∧ z.1.2 = z.1.1.1.map (fun _ => true) ∧
    ∀ n, CacheSize t n → CacheSize z.2 (n+3) := by
  let C := right p w.key
  let q := pluginNonce p i
  let d := digest p (w.record 0) (C.nym w) C.context q
  change z ∈ support (deliver <$> (C.boundRead e w q d p.cyclic t >>= save e C w.key i)) at hz
  rw [support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [mem_support_bind_iff] at hy
  obtain ⟨v,hv,hy⟩ := hy
  have obs : (v.1.map Prod.fst,v.2) ∈ support (TripleReplay.ps e C w q d p.cyclic t) := by
    unfold TripleReplay.ps
    rw [support_map]
    exact ⟨v,hv,rfl⟩
  have stable := TripleReplay.ps_replay e C w q d p.cyclic t ok obs
  obtain ⟨_,correct,_⟩ := C.bound_real_ok e w q d p.cyclic t ok hv
  simp only [save,stable.2,pure_bind,support_pure,Set.mem_singleton_iff] at hy
  subst y
  exact ⟨stable.1,rfl,rfl,correct.2.1⟩

omit [DecidableEq GT] in
theorem covered (finite : ∀ pk, ∃ n, CacheSize (initial pk) n) (M : Record)
    (ready : (DatePm.Ordered.ps p).Ready M) :
    Covered e base rounds s initial p M (relevant p) := by
  intro k u
  let pk := PS.publicKey p.bp₂ k
  let w := (config p).issuedHolder base M k u
  have ok : (right p w.key).Valid e w :=
    (fresh p M e base k u ready).2.2.1
  obtain ⟨n,size⟩ := finite pk
  refine Session.Held.finite_path (fun i t => holder p i e t w)
    (fun i t => Covers p i t pk (relevant p pk i t)) 3 ?_ ?_ (rounds pk) (s pk) (initial pk) n size
  · intro i t m sm d a active live
    classical
    unfold relevant
    exact Finset.mem_filter.mpr ⟨(Session.Held.mem_occupied sm a).mpr live,d,active⟩
  · intro i t m sm z hz
    exact (state e p i t w ok hz).2.2.2 m sm

/-- No per-call cover premise. Repeated nonces, occupied oracle entries
and adaptive reads are allowed, with their actual public costs. -/
theorem finite_history (finite : ∀ pk, ∃ n, CacheSize (initial pk) n)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val) :
    ∀ M : Record, M 0 = shown → visibleNym p M = nym → (DatePm.Ordered.ps p).Ready M →
      Bm p.gen p.domain M ≠ 0 →
      Session.tv (actualSession e base rounds s initial p M)
        (publicSession e base rounds s initial (published p) shown nym) ≤
      Session.average (actualSession e base rounds s initial p M)
        (Session.Held.cost (HeldPs.price (relevant p))) := by
  intro M h hy ready num
  exact adaptive e base rounds s initial shown nym p (relevant p) gen M h hy ready num
    (covered e base rounds s initial p finite M ready)

end DeviceBinding.TripleProfile.Swap.Held

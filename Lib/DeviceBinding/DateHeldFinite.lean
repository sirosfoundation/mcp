-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.HeldCover
import DeviceBinding.PSDateState
import DeviceBinding.DateHeldTransfer

/-! # A concrete prior cover for DATE

The table starts finitely occupied and the observer makes bounded reads.
Count each relevant occupied address once, before the next commitments.
The actual verifier replays the wallet replies on all supported outcomes.
-/

namespace DeviceBinding.DateComparison.Six.Transfer.Held
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {GT S : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

variable (rounds : HeldPs.Plan S (PSDate.Address GT 6 2 1) (Delivery GT))
    (s : VectorKey → S) (initial : HeldPs.Start (PSDate.Address GT 6 2 1))
    (pub : PSetup) (shown : BLSScalar)

variable (p : Parameters)

noncomputable def relevant : HeldPs.Cover (PSDate.Address GT 6 2 1) := by
  classical
  exact fun pk i t => (Session.Held.occupied t).filter fun a =>
    ∃ v, (pp p pk).named (pluginNonce i) a v

omit [DecidableEq GT] in
theorem state (i : Nonce) (t : PTable GT) (w : HeldPs.Owner)
    (ok : (pp p w.key).Valid w e)
    {z} (hz : z ∈ support (real p i e t w)) :
    (∀ a b, t a = some b → z.2 a = some b) ∧
    z.1.1.2 = z.2 ∧ z.1.2 = z.1.1.1.map (fun _ => true) ∧
    ∀ n, CacheSize t n → CacheSize z.2 (n+2) := by
  let C := pp p w.key
  let q := pluginNonce i
  let d := recipePs p.digest
  rw [real,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [recorded,mem_support_bind_iff] at hy
  obtain ⟨a,ha,hy⟩ := hy
  rw [support_map] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  have stable := (ps_rebuilt_stable C e p.cyclic w q d t ok hv).1
  rw [stable.2,pure_bind,support_pure,Set.mem_singleton_iff] at hy
  subst y
  refine ⟨stable.1,rfl,rfl,?_⟩
  unfold PSDate.Config.rebuilt at hv
  rw [support_map] at hv
  obtain ⟨a,ha,rfl⟩ := hv
  rw [mem_support_bind_iff] at ha
  obtain ⟨tape,ht,hr⟩ := ha
  let dg := d w.key C.context q (C.vector w tape.opening)
  have read : a ∈ support (C.twoRead e p.cyclic w q dg t) := by
    unfold PSDate.Config.twoRead
    rw [mem_support_bind_iff]
    exact ⟨tape,ht,hr⟩
  exact PSDate.Config.grows_two t a.2 (a.1.2 0) (a.1.2 1)
    (C.table_support e p.cyclic w q dg ok t read).2.2.2

omit [DecidableEq GT] in
theorem covered (finite : ∀ pk, ∃ n, CacheSize (initial pk) n) (M : Record)
    (ready : (DatePm.Ordered.ps p).Ready M) :
    Covered e base rounds s initial p M (relevant p) := by
  intro k u
  let pk := PS.publicKey p.bp₂ k
  let w := (config p).issuedHolder base M k u
  have ok : (pp p w.key).Valid w e :=
    (pp p pk).issuedValid e base M ready.lo ready.hi k u
  obtain ⟨n,size⟩ := finite pk
  refine Session.Held.finite_path (fun i t => real p i e t w)
    (fun i t => Covers p i t pk (relevant p pk i t)) 2 ?_ ?_ (rounds pk) (s pk) (initial pk) n size
  · intro i t m sm a v active live
    classical
    unfold relevant
    exact Finset.mem_filter.mpr ⟨(Session.Held.mem_occupied sm a).mpr live,v,active⟩
  · intro i t m sm z hz
    exact (state e p i t w ok hz).2.2.2 m sm

/-- No per-call cover premise. Repeated nonces, occupied oracle entries
and adaptive reads are allowed, with their actual public costs. -/
theorem finite_history (finite : ∀ pk, ∃ n, CacheSize (initial pk) n)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val) :
    ∀ M : Record, M 0 = shown → (DatePm.Ordered.ps p).Ready M →
      Bm p.gen p.domain M ≠ 0 →
      Session.tv (actualSession e base rounds s initial p M)
        (publicSession e base rounds s initial (pPublic p) shown) ≤
      Session.average (actualSession e base rounds s initial p M)
        (Session.Held.cost (HeldPs.price (relevant p))) := by
  intro M h ready num
  exact adaptive e base rounds s initial shown p (relevant p) gen M h ready num
    (covered e base rounds s initial p finite M ready)

end DeviceBinding.DateComparison.Six.Transfer.Held

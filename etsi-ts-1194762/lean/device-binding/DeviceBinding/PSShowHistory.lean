-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowAdaptive

/-! # One enrollment for the whole adaptive service

The honest issuer action has its own log. The public simulation can
dispense with the holder and that log. We compare the joint visible
history after projecting the log away, keeping the final state and table
for the continuation. -/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT S : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (p : Parameters) (M : Record) (k : Key)
local notation "P" => DatePm.Ordered.ps p
local notation "K" => PS.publicKey p.bp₂ k
local notation "W" => PSDate.Config.issuedHolder (config p) base M k
local notation "Y" => visibleNym p M

abbrev History (GT S : Type) := List Record × Calls GT S

noncomputable def service (a : Plan GT S) (s : S) (t : PTable GT) :
    ProbComp (History GT S × S × PTable GT) := do
  let (w,t',rows) ← enroll e base p M k t []
  (fun h => ((rows,h),h.2)) <$> play (realCall e p w) (a K) s t'

noncomputable def mimic (a : Plan GT S) (pub : Public) (shown : BLSScalar)
    (nym : BlsG1) (pk : VectorKey) (s : S) (t : PTable GT) : ProbComp (S × PTable GT) :=
  Prod.snd <$> play (idealCall e base pub shown nym pk) (a pk) s t

noncomputable def charge (a : Plan GT S) (s : S) (t : PTable GT) : ℝ≥0∞ :=
  Session.average (service e base p M k a s t) fun z => Session.Held.ledger (fee p K) z.1.2

variable (a : Plan GT S) (s : S) (t : PTable GT)
    (ready : (DatePm.Ordered.ps p).Ready M)
include ready

theorem service_law :
    service e base p M k a s t =
      (do let u ← ((config p).signer e base).draw k
          (fun h => (([M],h),h.2)) <$> play (realCall e p (W u)) (a K) s t) := by
  rw [service,enrolled e base p M k t ready,bind_assoc]
  simp only [pure_bind]

theorem supported {z} (hz : z ∈ support (service e base p M k a s t)) :
    z.1.1 = [M] ∧ z.2 = z.1.2.2 ∧
    Session.Follows (fun u v => OracleObservation.Extends v u) t z.1.2.1 z.2.2 ∧
    ∀ n, CacheSize t n → CacheSize z.2.2 (n + reads (a K) + 3*(a K).length) := by
  rw [service_law e base p M k a s t ready] at hz
  simp only [mem_support_bind_iff,support_map] at hz
  obtain ⟨u,_,h,hh,rfl⟩ := hz
  have v : (right p (W u).key).Valid e (W u) := (fresh p M e base k u ready).2.2.1
  exact ⟨rfl,rfl,consistent e p (W u) v (a K) s t hh,
    fun n ht => size _ (growth e p (W u) v) (a K) s t n ht hh⟩

theorem compare (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (n : ℕ) (size : CacheSize t n) :
    Session.tv ((fun z => z.1.2) <$> service e base p M k a s t)
      (play (idealCall e base (published p) (M 0) Y K) (a K) s t) ≤
    charge e base p M k a s t := by
  let : MeasurableSpace (Calls GT S) := ⊤
  let sim := play (idealCall e base (published p) (M 0) Y K) (a K) s t
  let draw := ((config p).signer e base).draw k
  have erase : (do let _ ← draw
                   sim) =ᵈ sim := EvalDistEq.bind_const _ _
  rw [Session.tv,measureETVDist_congr EvalDistEq.rfl erase.symm]
  simp only [charge,service_law e base p M k a s t ready,map_bind,Functor.map_map,
    Session.underBind,Session.underMap]
  refine (Session.weighted draw draw _ _ _ ?_).trans_eq (by rw [Session.same,zero_add])
  intro u _
  change Session.tv (id <$> play (realCall e p (W u)) (a K) s t) sim ≤ _
  rw [id_map]
  exact adaptive e base p M k u ready gen (a K) s t n size

theorem continuation (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (n : ℕ) (size : CacheSize t n) :
    Session.tv (Prod.snd <$> service e base p M k a s t)
      (mimic e base a (published p) (M 0) Y K s t) ≤ charge e base p M k a s t := by
  have h := (DateComparison.keep_cost _ _ Prod.snd).trans
    (compare e base p M k a s t ready gen n size)
  rw [Functor.map_map] at h
  have eq : Prod.snd <$> service e base p M k a s t =
      (Prod.snd ∘ (fun z => z.1.2)) <$> service e base p M k a s t := by
    rw [service_law e base p M k a s t ready]
    simp only [map_bind,Functor.map_map]
    rfl
  rw [eq]
  exact h

end DeviceBinding.HonestShows

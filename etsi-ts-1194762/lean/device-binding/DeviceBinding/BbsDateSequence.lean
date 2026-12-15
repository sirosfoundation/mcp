-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDateAdaptive

/-! # Exact BBS and DATE view laws along distinct nonces

The BBS role does not separately absorb the DATE digest. Distinct
nonces are sufficient for both roles. We assume no external queries
between the calls in this corollary. -/
namespace DeviceBinding.BbsDate.Repeated
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy
open Config Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N U : ℕ} {S A Msg : Type} {C : Config L N Msg}
local notation "Cache₂" => Single.Table
local notation "Addr" => Addresses
local notation "Query" => C.Single U
local notation "Y" => Single.Output L N Msg
local notation "Steps" => List (Step S Cache₂ Query Y)
local notation "Rounds" => List (Round S Addr FieldWord Query Y)
local notation "Log" => History S Cache₂ Query Y
variable (w u : Witness BLSScalar BlsG1 U N)
    (x : BLSScalar) (aux : IssuerSample BlsG1)


theorem apart (r v : Query) (diff : r.nonce ≠ v.nonce) (a : Addresses)
    (h : r.InScope a) (g : v.InScope a) : False := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact diff (r.identifies h g).1

theorem outside (r : Query) {t t' : Cache₂} (h : r.ExtendsByTwo t t') (a : Addresses)
    (ha : ¬ r.InScope a) : t' a = t a := by
  obtain ⟨_,i,j,hi,hj,he⟩ := h
  exact he a (fun e => ha (e.symm ▸ hi)) (fun e => ha (e.symm ▸ hj))

def next (r : Query) : Step Unit Cache₂ Query Y :=
  ⟨fun _ t => pure (r,(),t),fun _ _ _ => ()⟩

theorem fresh_list (right : Kernel Query Cache₂ Y) (ok : Query → Prop)
    (kept : ∀ r, ok r → ∀ t, ∀ z ∈ support (right r t), ∀ x,
      ¬ r.InScope x → z.2 x = t x)
    (rs : List Query) (t : Cache₂) (valid : ∀ r ∈ rs, ok r) (clean : ∀ r ∈ rs, Fresh r t)
    (distinct : rs.Pairwise (fun i j => i.nonce ≠ j.nonce)) :
    OnPath right (fun r u => ok r ∧ Fresh r u) (rs.map next) () t := by
  induction rs generalizing t with
  | nil => trivial
  | cons r rs ih =>
    rw [List.pairwise_cons] at distinct
    simp only [List.map_cons,OnPath,next,support_pure,Set.mem_singleton_iff]
    intro q hq
    subst q
    have vr := valid r (List.mem_cons_self ..)
    refine ⟨⟨vr,clean _ (List.mem_cons_self ..)⟩,?_⟩
    intro z hz
    refine ih z.2 (fun a ha => valid a (List.mem_cons_of_mem _ ha)) ?_ distinct.2
    intro a ha x hx
    exact (kept r vr t z hz x (fun hr => apart r a (distinct.1 a ha) x hr hx)).trans
      (clean a (List.mem_cons_of_mem _ ha) x hx)


theorem fresh_schedule (gen : aux.Valid x) (rs : List Query) (t : Cache₂)
    (valid : ∀ r ∈ rs, r.Eligible w x)
    (clean : ∀ r ∈ rs, Fresh r t)
    (distinct : (rs.map fun r => r.nonce).Nodup) :
    run (real w) (rs.map next) () t =ᵈ run (publicSim aux) (rs.map next) () t := by
  refine freshPrivacy w x aux gen _ _ _ (fresh_list _ _ ?_ _ t valid clean
    (List.pairwise_map.mp distinct))
  exact fun r _ u z hz => outside r (r.public_cache aux u hz)

theorem fresh_schedule_two (rs : List Query) (t : Cache₂)
    (valid : ∀ r ∈ rs, r.Eligible w x ∧ r.Eligible u x)
    (clean : ∀ r ∈ rs, Fresh r t)
    (distinct : (rs.map fun r => r.nonce).Nodup) :
    run (real w) (rs.map next) () t =ᵈ run (real u) (rs.map next) () t := by
  refine freshTwo w u x _ _ _ (fresh_list _ _ ?_ _ t valid clean
    (List.pairwise_map.mp distinct))
  exact fun r _ a z hz => outside r (r.wallet_cache u a hz)

end DeviceBinding.BbsDate.Repeated

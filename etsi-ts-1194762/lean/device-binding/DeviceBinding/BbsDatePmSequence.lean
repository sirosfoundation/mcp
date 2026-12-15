-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmScope
import DeviceBinding.BbsDatePmAdaptive

/-! # Exact history laws for disjoint nonce scopes

The configuration stays fixed across calls. The public sampler choice
can vary. Initial cache entries outside every listed scope are allowed. -/

namespace DeviceBinding.BbsDatePm.Repeated
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy
open Config Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {S A Msg : Type}
local notation "Cache₃" => Cache Addresses FieldWord
local notation "Addr" => Addresses
local notation "Query" => Request L N U k Msg
local notation "Y" => Option (Decorated (Packet L N k Msg))
local notation "Steps" => List (Step S Cache₃ Query Y)
local notation "Rounds" => List (Round S Addr FieldWord Query Y)
local notation "Log" => History S Cache₃ Query Y
local notation "Person" => Query → Witness BLSScalar BlsG1 U N
variable (w u : Request L N U k Msg → Witness BLSScalar BlsG1 U N)
    (x : BLSScalar) (aux : IssuerSample BlsG1)

def Apart (r v : Query) := r.cfg = v.cfg ∧ r.p.nonce ≠ v.p.nonce

theorem apart (r v : Query) (diff : Apart r v)
    (a : Addresses) (f : r.cfg.InScope r.p a) (g : v.cfg.InScope v.p a) : False := by
  rcases r with ⟨C,p,h,d,ny⟩
  rcases v with ⟨E,q,i,b,m⟩
  obtain ⟨eq,ne⟩ := diff
  change C = E at eq
  subst E
  exact C.different_nonce p h ne a f g

theorem outside (r : Query) (t : Cache₃) (z : Y × Cache₃)
    (hz : z ∈ support (real w r t)) :
    ∀ a, ¬ r.cfg.InScope r.p a → z.2 a = t a := by
  rw [real,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  intro a ha
  exact (r.cfg.outside r.p (w r) (splitCache t) _ hy a ha).trans
    (congrFun (cache_split t) a)

theorem simulated_outside (gen : aux.Valid x) (r : Query) (ok : Eligible w x r)
    (t : Cache₃) (z : Y × Cache₃) (hz : z ∈ support (publicSim aux r t)) :
    ∀ a, ¬ r.cfg.InScope r.p a → z.2 a = t a := by
  rw [publicSim,← ok.2.2,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rcases r.cfg.simulator_support r.p (w r) r.pos r.direct x ok.1 ok.2.1 aux gen _ hy with rfl|h
  · exact fun a _ => congrFun (cache_split t) a
  exact outside w r t _ (by rw [real,support_map]; exact ⟨_,h,rfl⟩)

def next (r : Query) : Step Unit Cache₃ Query Y :=
  ⟨fun _ t => pure (r,(),t),fun _ _ _ => ()⟩

theorem fresh_list (right : Kernel Query Cache₃ Y) (ok : Query → Prop)
    (kept : ∀ r, ok r → ∀ t, ∀ z ∈ support (right r t), ∀ x,
      ¬ r.cfg.InScope r.p x → z.2 x = t x)
    (rs : List Query) (t : Cache₃) (valid : ∀ r ∈ rs, ok r) (clean : ∀ r ∈ rs, Fresh r t)
    (distinct : rs.Pairwise Apart) :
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


theorem fresh_schedule (gen : aux.Valid x) (rs : List Query) (t : Cache₃)
    (valid : ∀ r ∈ rs, Eligible w x r)
    (clean : ∀ r ∈ rs, Fresh r t)
    (distinct : rs.Pairwise Apart) :
    run (real w) (rs.map next) () t =ᵈ run (publicSim aux) (rs.map next) () t := by
  refine freshPrivacy w x aux gen _ _ _ (fresh_list _ _ ?_ _ t valid clean
    distinct)
  exact simulated_outside w x aux gen

theorem fresh_schedule_two (rs : List Query) (t : Cache₃)
    (valid : ∀ r ∈ rs, Eligible w x r ∧ Eligible u x r)
    (clean : ∀ r ∈ rs, Fresh r t)
    (distinct : rs.Pairwise Apart) :
    run (real w) (rs.map next) () t =ᵈ run (real u) (rs.map next) () t := by
  refine freshTwo w u x _ _ _ (fresh_list _ _ ?_ _ t valid clean
    distinct)
  exact fun r _ => outside u r

end DeviceBinding.BbsDatePm.Repeated

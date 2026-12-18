-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorDetect
import DeviceBinding.SharpEligibilityKeys

/-! Exact cost of suppressing releases that touch the prior. The
presentation simulator is given the public request, prior, and whether
both calls succeeded. The issuer-side observation keeps the actual
ordered attempts, replies and log. No presenter choice is needed. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

open Socket.Credential Session
open Privacy.Sampled (Scope Inputs)
open Privacy.Exact (Charge)
open Eligibility (CanSign AdmittedWhenSignable)

variable {Raw : Type} [DecidableEq Address]

section Fixed

variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table)

noncomputable def suppressPresentation (enabled : Bool) :
    ProbComp (Option (PluginNonce × Privacy.Full)) :=
  if enabled then do
    let n ← nonce
    (fun z => some (n,z)) <$> Privacy.priorFull p d n hash cyclic initial
  else pure none

noncomputable def suppressed : ProbComp (View Raw) := do
  let z ← (simulateQ (signer p x policy) (requests i j)).run []
  Prod.mk (evidence p d x policy initial z.1 z.2) <$>
    suppressPresentation p d hash cyclic nonce initial (z.1.1.isSome && z.1.2.isSome)

/-- The contact test forgets the front, but the laws compared by this
charge still include the front and decision even on a wallet abort. -/
theorem full_charge (n : PluginNonce) (w : Credential) (ready : Ready p d w x) :
    Charge (fun v => Privacy.Exact.contact p d hash initial (Privacy.released n v))
      (Privacy.observed p d n hash cyclic w x initial)
      (Privacy.priorFull p d n hash cyclic initial) := by
  have mass := Privacy.Exact.contact_mass p d n hash cyclic w x initial
  have never := Privacy.Exact.no_contact p d n hash cyclic w x initial ready
  rw [prEvent_map] at mass never
  exact ⟨(Privacy.prior_full_cost p d n hash cyclic w x initial ready).trans_le mass.symm.le,never⟩

local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point

theorem suppressed_charge (setup : Setup p x)
    (ok : CanSign p policy i ∧ CanSign p policy j →
      Cleared p d policy i ∧ Cleared p d policy j) (side : Bool) :
    Charge (Touched hash)
      (Common.real p d hash cyclic x policy i j nonce initial side)
      (suppressed p d hash cyclic x policy i j nonce initial) := by
  rw [real_law,suppressed,requests_law]
  simp only [bind_assoc,pure_bind]
  refine Charge.bind _ _ _ (fun e => Charge.bind _ _ _ (fun f => ?_))
  by_cases stop : I e = none ∨ J f = none
  · have off : ((receipts p x policy i j e f).1.isSome &&
        (receipts p x policy i j e f).2.isSome) = false := by
      rcases stop with miss | miss <;> simp [receipts,reply,entry,Holder.ask,miss]
    rw [refusal p d hash cyclic x policy i j nonce initial side e f stop,off]
    simp only [suppressPresentation,Bool.false_eq_true,ite_false,map_pure]
    refine ⟨(same _).trans_le zero_le,?_⟩
    simp [Touched]
  obtain ⟨ni,nj⟩ := not_or.mp stop
  obtain ⟨left,right⟩ := ok ⟨((Eligibility.issue_success p policy i x e).mp ni).1,
    ((Eligibility.issue_success p policy j x f).mp nj).1⟩
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ni
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp nj
  obtain ⟨_,ui,wi⟩ := row_ready p d x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := row_ready p d x policy setup j right f hb
  let w := choose (signedRow i a) (signedRow j b) side
  have ready : Ready p d w x := by
    cases side
    · exact wi
    · exact wj
  have answers : receipts p x policy i j e f = (some a.reply,some b.reply) := by
    simp [receipts,reply,entry,Holder.ask,ha,hb]
  rw [both p d hash cyclic x policy i j nonce initial side e f a b ha hb ui uj,answers]
  simp only [Option.isSome_some,Bool.and_self,suppressPresentation,ite_true,map_bind,
    Functor.map_map]
  refine Charge.bind nonce _ _ (fun n => ?_)
  let given := evidence p d x policy initial (some a.reply,some b.reply) (ledger i j e f)
  exact (full_charge p d hash cyclic x initial n w ready).post
    (fun v => (given,some (n,v))) (Touched hash) (fun v => detects hash (given,some (n,v)))

end Fixed

variable (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

noncomputable def suppressSample : ProbComp (View Raw) := do
  let k ← keys
  let p := R.parameters k
  suppressed p (s.range p) s.hash R.cyclic k (R.policy p)
    (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p)

theorem suppress_charge (ok : AdmittedWhenSignable R i j s) (side : Bool) :
    Charge (Touched s.hash) (Common.sampled s R i j side) (suppressSample s R i j) := by
  rw [sampled_law,suppressSample]
  refine Charge.bind keys _ _ (fun k => ?_)
  let p := R.parameters k
  exact suppressed_charge p (s.range p) s.hash R.cyclic k (R.policy p)
    (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) (R.setup k)
    (ok p (R.installed k)) side

end DeviceBinding.SharpDate.Honest.Online.Common.Prior

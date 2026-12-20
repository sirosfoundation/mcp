-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommonSampled
import DeviceBinding.SharpPrivacyDecision

/-! One presentation after two actual issuance attempts. The observer
keeps the common issuer draw, both attempts, replies and successful rows.
Only the permission bit is passed from this history to the presentation
simulator. The logical table is initially empty. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))

section Fixed
variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce)

/-- On a signing refusal no nonce is drawn. If both calls succeeded,
retain the complete observation even when a wallet guard fails. -/
noncomputable def simulatePresentation (enabled : Bool) :
    ProbComp (Option (PluginNonce × Privacy.Full)) :=
  if enabled then do
    let n ← nonce
    (fun z => some (n,z)) <$> Privacy.simulateFull p d n hash cyclic E
  else pure none

/-- The signer is unchanged. The issuer-side observation is attached
outside the presentation simulator. -/
noncomputable def simulatedAt : ProbComp (View Raw) := do
  let z ← (simulateQ (signer p x policy) (requests i j)).run []
  Prod.mk (evidence p d x policy E z.1 z.2) <$>
    simulatePresentation p d hash cyclic nonce (z.1.1.isSome && z.1.2.isSome)

local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point

theorem simulatedAt_law (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j) (side : Bool) :
    real p d hash cyclic x policy i j nonce E side =ᵈ
      simulatedAt p d hash cyclic x policy i j nonce := by
  rw [real_law,simulatedAt,requests_law]
  simp only [bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f => ?_
  by_cases stop : I e = none ∨ J f = none
  · have off : ((receipts p x policy i j e f).1.isSome &&
        (receipts p x policy i j e f).2.isSome) = false := by
      rcases stop with miss | miss <;> simp [receipts,reply,entry,Holder.ask,miss]
    rw [refusal p d hash cyclic x policy i j nonce E side e f stop,off]
    simp only [simulatePresentation,Bool.false_eq_true,ite_false,map_pure]
    exact EvalDistEq.rfl
  obtain ⟨ni,nj⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ni
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp nj
  obtain ⟨_,ui,wi⟩ := row_ready p d x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := row_ready p d x policy setup j right f hb
  have ready : Ready p d (choose (signedRow i a) (signedRow j b) side) x := by
    cases side
    · exact wi
    · exact wj
  have answers : receipts p x policy i j e f = (some a.reply,some b.reply) := by
    simp [receipts,reply,entry,Holder.ask,ha,hb]
  rw [both p d hash cyclic x policy i j nonce E side e f a b ha hb ui uj,answers]
  simp only [Option.isSome_some,Bool.and_self,simulatePresentation,ite_true,map_bind,
    Functor.map_map]
  refine EvalDistEq.bind_right _ fun n => ?_
  exact (Privacy.full_privacy p d n hash cyclic _ x ready).map
    (fun z => (evidence p d x policy E (some a.reply,some b.reply) (ledger i j e f),some (n,z)))

end Fixed

variable (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

noncomputable def simulated : ProbComp (View Raw) := do
  let k ← keys
  let p := R.parameters k
  simulatedAt p (s.range p) s.hash R.cyclic k (R.policy p)
    (holderAt i p) (holderAt j p) (s.nonce p)

theorem simulated_law
    (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
    (empty : ∀ p, R.Installed p → s.prior p = E) (side : Bool) :
    sampled s R i j side =ᵈ simulated s R i j := by
  rw [sampled_law,simulated]
  refine EvalDistEq.bind_right _ fun k => ?_
  let p := R.parameters k
  have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := R.cyclic
  obtain ⟨left,right⟩ := admission p (R.installed k)
  change real p (s.range p) s.hash cyc k (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) (s.prior p) side =ᵈ _
  rw [empty p (R.installed k)]
  exact simulatedAt_law p (s.range p) s.hash cyc k (R.policy p)
    (holderAt i p) (holderAt j p) (s.nonce p) (R.setup k) left right side

end DeviceBinding.SharpDate.Honest.Online.Common

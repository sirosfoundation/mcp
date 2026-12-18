-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecCommonPrivacy

/-! One presentation after two actual issuance attempts. The observer
keeps the common issuer draw, both attempts, replies and successful rows.
The presentation simulator receives the permission bit and the
publicly disclosed values. The logical table is initially empty. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw : Type} [DecidableEq (Address L N D)]
local notation "E" => (fun _ : Address L N D => (none : Option FieldWord))

section Fixed
variable (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce)

/-- On a signing refusal no nonce is drawn. If both calls succeeded,
retain the complete observation even when a wallet guard fails. -/
noncomputable def simulatePresentation (seen : Fin D → BLSScalar) (enabled : Bool) :
    ProbComp (Option (PluginNonce × Privacy.Full L N D)) :=
  if enabled then do
    let n ← nonce
    (fun z => some (n,z)) <$> Privacy.simulateFull p n hash cyclic E seen
  else pure none

/-- The signer is unchanged. The issuer-side observation is attached
outside the presentation simulator. -/
noncomputable def simulatedAt : ProbComp (View L N D Raw) := do
  let z ← (simulateQ (signer p x policy) (requests i j)).run []
  Prod.mk (evidence p x policy E z.1 z.2) <$>
    simulatePresentation p hash cyclic nonce (Privacy.Single.seen p policy i.raw) (z.1.1.isSome && z.1.2.isSome)

local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point

theorem simulatedAt_law (setup : Setup p x)
    (left : Cleared p policy i) (right : Cleared p policy j) (same : Matched p policy i j) (side : Bool) :
    real p hash cyclic x policy i j nonce E side =ᵈ
      simulatedAt p hash cyclic x policy i j nonce := by
  rw [real_law,simulatedAt,requests_law]
  simp only [bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f => ?_
  by_cases stop : I e = none ∨ J f = none
  · have off : ((receipts p x policy i j e f).1.isSome &&
        (receipts p x policy i j e f).2.isSome) = false := by
      rcases stop with miss | miss <;> simp [receipts,reply,entry,Holder.ask,miss]
    rw [refusal p hash cyclic x policy i j nonce E side e f stop,off]
    simp only [simulatePresentation,Bool.false_eq_true,ite_false,map_pure]
    exact EvalDistEq.rfl
  obtain ⟨ni,nj⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ni
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp nj
  have ui := (row_ready p x policy setup i left e ha).2.1
  have uj := (row_ready p x policy setup j right f hb).2.1
  obtain ⟨ready,shown⟩ := eligible p x policy i j side setup left right same e f ha hb
  have answers : receipts p x policy i j e f = (some a.reply,some b.reply) := by
    simp [receipts,reply,entry,Holder.ask,ha,hb]
  rw [both p hash cyclic x policy i j nonce E side e f a b ha hb ui uj,answers]
  simp only [Option.isSome_some,Bool.and_self,simulatePresentation,ite_true,map_bind,
    Functor.map_map]
  refine EvalDistEq.bind_right _ fun n => ?_
  have h := Privacy.full_privacy p n hash cyclic _ x ready
  rw [shown] at h
  exact h.map
    (fun z => (evidence p x policy E (some a.reply,some b.reply) (ledger i j e f),some (n,z)))

end Fixed

end DeviceBinding.SharpVec.Honest.Online.Common

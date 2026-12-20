-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFixedPrior
import DeviceBinding.SharpPrivacyRetained
import DeviceBinding.SharpPrivacyPair

/-! Lift the fixed-prior two-wallet equality to the actual covered
one-call raw signer. Retain the issuer scalar, the signing draw and the
public observation while erasing the differing issuance inputs and tag.
Neither side conditions on success. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace FixedPrior

open Honest (Setup Policy Admissible)
open Sampled
open Honest.Online (Registration)

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h v : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)
    (m' : Raw) (pk' : BlsG1) (h' v' : BLSScalar) [DecidableEq Address]

local notation "View" => view (Raw := Raw) p d hash x
local notation "Left" => attempt p d hash cyclic x policy m pk h nonce start
local notation "Right" => attempt p d hash cyclic x policy m' pk' h' nonce start

theorem same_draw (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (ok' : Admissible p d policy m' pk' h' v') (e : BLSScalar) :
    View <$> Left e =ᵈ View <$> Right e := by
  have E := refusal_iff p d x policy m pk h v setup ok e
  have E' := refusal_iff p d x policy m' pk' h' v' setup ok' e
  unfold attempt
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    rw [E'.mpr (E.mp hs)]
  | some a =>
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (E.mpr u))
    have R : Honest.issue p x policy m' pk' e ≠ none := mt E'.mp H
    obtain ⟨b,signed⟩ := Option.ne_none_iff_exists'.mp R
    rw [signed,after_eq,after_eq]
    have left := (Honest.ready_of_issue p d x policy m pk h v setup ok e hs).2
    have right := (Honest.ready_of_issue p d x policy m' pk' h' v' setup ok' e signed).2
    exact EvalDistEq.bind_right nonce fun n =>
      (full_two p d n hash cyclic _ start _ x left right).map (released n)

theorem raw_two (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (ok' : Admissible p d policy m' pk' h' v') :
    View <$> Honest.trial p d hash cyclic x policy m pk h nonce start =ᵈ
      View <$> Honest.trial p d hash cyclic x policy m' pk' h' nonce start := by
  rw [trial_eq,trial_eq,map_bind,map_bind]
  exact EvalDistEq.bind_right _ fun e => same_draw p d hash cyclic x policy m pk h v nonce
    start m' pk' h' v' setup ok ok' e

variable (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

theorem at_key (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (ok' : good s R j (R.parameters k)) :
    coinAt s R i k =ᵈ coinAt s R j k := by
  let u := R.parameters k
  rw [coinAt_law s R i k ok,coinAt_law s R j k ok']
  obtain ⟨a,ha⟩ := ok
  obtain ⟨b,hb⟩ := ok'
  refine EvalDistEq.map ?_ _
  refine EvalDistEq.bind_right _ fun e => ?_
  exact (same_draw u (s.range u) s.hash R.cyclic k (R.policy u) (i.raw u)
    (i.point u) (i.holder u) a (s.nonce u) (s.prior u) (j.raw u) (j.point u)
    (j.holder u) b (R.setup k) ha hb e).map (Prod.mk e)

theorem coin_two (ok : ∀ u, R.Installed u → good s R i u ∧ good s R j u) :
    coinReal s R i =ᵈ coinReal s R j := by
  rw [coinReal_law,coinReal_law]
  refine EvalDistEq.bind_right _ fun k => ?_
  obtain ⟨a,b⟩ := ok _ (R.installed k)
  exact (at_key s R i j k a b).map (Prod.mk k)

theorem key_two (ok : ∀ u, R.Installed u → good s R i u ∧ good s R j u) :
    keyReal s R i =ᵈ keyReal s R j := by
  rw [← forget_coin,← forget_coin]
  exact (coin_two s R i j ok).map _

theorem sampled_two (ok : ∀ u, R.Installed u → good s R i u ∧ good s R j u) :
    real s R i =ᵈ real s R j := by
  rw [← (forget_key s R i).1,← (forget_key s R j).1]
  exact (key_two s R i j ok).map _

/-- The non-vacuous two-plan regression. The explicitly extended
policy admits two different holder points at all installed issuers.
The related generators do not support a binding inference. -/
theorem fixture_two (basis : Fixture.Basis) (rule : Digest)
    (nonces : Parameters → ProbComp PluginNonce) (prior : Parameters → Table) :
    let S := PairTest.common rule nonces prior
    let P := PairTest.registration basis
    coinReal S P (PairTest.first basis) =ᵈ coinReal S P (PairTest.second basis) :=
  coin_two _ _ _ _ (PairTest.covered basis rule nonces prior)

end FixedPrior

end DeviceBinding.SharpDate.Privacy

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonRates
import DeviceBinding.SharpReplayRational

/-! The second of two issuance replies for the very same request can be
presented with a completed audit while the two replies differ. The
exponents below witness support of the real signing draws. They are
never supplied to the wallet or fixed in the experiment. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i : Holder Raw)
    (nonce : ProbComp PluginNonce)
local notation "I" => issue p x policy i.raw i.point

theorem distinct_issues (setup : Setup p x) (ok : Cleared p d policy i) :
    ∃ (e f : BLSScalar) (a b : Entry Raw),
      I e = some a ∧ I f = some b ∧ a.reply ≠ b.reply := by
  obtain ⟨v,hv⟩ := ok
  have req := request_eq p d x policy i.raw i.point i.scalar v setup hv
  have can (e : BLSScalar) (den : x + e ≠ 0) : I e ≠ none := by
    have issued : sign p x (i.point,v) e ≠ none := by
      rw [ne_eq,refused]
      exact not_or.mpr ⟨den,hv.numerator⟩
    obtain ⟨sig,hs⟩ := Option.ne_none_iff_exists'.mp issued
    simp [issue,req,hs]
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp
    (can (1-x) (by rw [add_sub_cancel]; exact one_ne_zero))
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp
    (can (2-x) (by rw [add_sub_cancel]; decide))
  refine ⟨1-x,2-x,a,b,ha,hb,?_⟩
  intro eq
  have h := congrArg Prod.snd eq
  rw [(exact_entry p x policy i.raw i.point _ ha).1,
      (exact_entry p x policy i.raw i.point _ hb).1] at h
  exact (by decide : (1 : BLSScalar) ≠ 2) (sub_left_inj.mp h)

variable [DecidableEq Address]

theorem duplicate_support (setup : Setup p x) (ok : Cleared p d policy i) :
    ∃ z ∈ support (auditReal p d hash cyclic x policy i i nonce true),
      Complete z ∧ ∃ a b, z.1.1.log = [a,b] ∧ a.reply ≠ b.reply := by
  obtain ⟨e,f,a,b,ha,hb,ne⟩ := distinct_issues p d x policy i setup ok
  obtain ⟨_,ui,_⟩ := row_ready p d x policy setup i ok e ha
  obtain ⟨_,uj,ready⟩ := row_ready p d x policy setup i ok f hb
  obtain ⟨n,hn⟩ := support_nonempty nonce
  let w := choose (signedRow i a) (signedRow i b) true
  have pos : 0 < Pr{let z ← audited p d n hash cyclic w}[HasSiblings z] := by
    rw [audited_rate p d n hash cyclic w x ready]
    refine ENNReal.mul_pos (pow_ne_zero _ (ne_of_gt ?_)) Replay.HonestRun.hitRate_pos.ne'
    rw [tsub_pos_iff_lt,fee,ENNReal.inv_lt_one]
    exact_mod_cast (by decide : 1 < blsOrder)
  obtain ⟨y,hy,yes⟩ := (prEvent_pos_iff _ _).mp pos
  let given := evidence p d x policy (fun _ => none) (some a.reply,some b.reply) (ledger i i e f)
  refine ⟨((given,some (n,Privacy.scored p d n hash x y.1)),y.2),?_,yes,a,b,?_,ne⟩
  · rw [auditReal_law,mem_support_bind_iff]
    refine ⟨e,mem_support_uniformSample _,?_⟩
    rw [mem_support_bind_iff]
    refine ⟨f,mem_support_uniformSample _,?_⟩
    rw [audit_issued p d hash cyclic x policy i i nonce true e f a b ha hb ui uj,
      mem_support_bind_iff]
    refine ⟨n,hn,?_⟩
    rw [support_map]
    exact ⟨y,hy,rfl⟩
  · change successful p x policy (ledger i i e f) = [a,b]
    rw [ledger_log,ha,hb]
    rfl

end DeviceBinding.SharpDate.Honest.Online.Common

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecCommonRate

/-! The two actual signing outcomes remain observable even after
the second call, including after a refusal on the first. The exact
joint rate holds also when both requests repeat the same input. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee cancellation)
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw : Type}
    (p : Config L N D) (x : BLSScalar) (policy : Policy L Raw)
    (i j : Holder L Raw)

noncomputable def chance (ok : Bool) : ℝ≥0∞ := if ok then 1 - fee else fee

theorem single_reply (setup : Setup p x) (cleared : Cleared p policy i) (ok : Bool) :
    Pr{let e ← $ᵗ BLSScalar}[(reply p x policy (i.ask,e)).isSome = ok] = chance ok := by
  have E := issue_iff p x policy i.raw i.point i.scalar setup cleared
  cases ok
  · refine Eq.trans ?_ (cancellation x)
    refine prEvent_congr _ _ _ (fun e => ?_)
    rw [← E e]
    cases he : issue p x policy i.raw i.point e <;> simp [reply,entry,Holder.ask,he]
  · change _ = 1 - fee
    rw [← cancellation x,← prEvent_not_eq_one_sub]
    refine prEvent_congr _ _ _ (fun e => ?_)
    rw [← E e]
    cases he : issue p x policy i.raw i.point e <;> simp [reply,entry,Holder.ask,he]

def flags (z : View L N D Raw) : Bool × Bool :=
  (z.1.replies.1.isSome,z.1.replies.2.isSome)

variable (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (nonce : ProbComp PluginNonce) (initial : Table L N D)
    [DecidableEq (Address L N D)] (side : Bool)

local notation "T" => real p hash cyclic x policy i j nonce initial side

theorem flags_law :
    flags <$> T =ᵈ (do
      let e ← $ᵗ BLSScalar
      let f ← $ᵗ BLSScalar
      pure ((reply p x policy (i.ask,e)).isSome,(reply p x policy (j.ask,f)).isSome)) := by
  simp only [real_law,map_bind]
  refine EvalDistEq.bind_right _ fun e => EvalDistEq.bind_right _ fun f => ?_
  simp only [onCoins,Functor.map_map]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const
    (proceed p hash cyclic policy i j nonce initial side (receipts p x policy i j e f))
    (pure ((reply p x policy (i.ask,e)).isSome,(reply p x policy (j.ask,f)).isSome))

theorem flags_rate (setup : Setup p x)
    (left : Cleared p policy i) (right : Cleared p policy j) (a b : Bool) :
    Pr{let z ← T}[flags z = (a,b)] = chance a * chance b := by
  have E := (flags_law p x policy i j hash cyclic nonce initial side).prEvent_eq
    (fun z => z = (a,b))
  rw [prEvent_map] at E
  refine E.trans ?_
  have split := prEvent_bind_bind_and ($ᵗ BLSScalar) ($ᵗ BLSScalar)
    (fun e => (reply p x policy (i.ask,e)).isSome = a)
    (fun f => (reply p x policy (j.ask,f)).isSome = b)
  rw [single_reply p x policy i setup left a,single_reply p x policy j setup right b] at split
  simpa only [prEvent_norm,Prod.mk.injEq] using split

theorem two_attempts {z : View L N D Raw} (hz : z ∈ support (T)) :
    ∃ e f, z.1.calls = ledger i j e f ∧ z.1.replies = receipts p x policy i j e f ∧
      z.1.log = (issue p x policy i.raw i.point e).toList ++
        (issue p x policy j.raw j.point f).toList ∧
      ((issue p x policy i.raw i.point e = none ∨ issue p x policy j.raw j.point f = none) →
        z.2 = none) := by
  rw [real_law,mem_support_bind_iff] at hz
  obtain ⟨e,_,h⟩ := hz
  rw [mem_support_bind_iff] at h
  obtain ⟨f,_,h⟩ := h
  refine ⟨e,f,?_⟩
  have imp : (issue p x policy i.raw i.point e = none ∨
      issue p x policy j.raw j.point f = none) → z.2 = none := by
    intro miss
    rw [refusal p hash cyclic x policy i j nonce initial side e f miss,support_pure,
      Set.mem_singleton_iff] at h
    exact congrArg Prod.snd h
  rw [onCoins,support_map] at h
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨rfl,rfl,ledger_log p x policy i j e f,imp⟩

end DeviceBinding.SharpVec.Honest.Online.Common

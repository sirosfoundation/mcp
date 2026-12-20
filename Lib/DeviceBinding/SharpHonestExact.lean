-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestTrial

/-! Exact success probabilities from the three independent exceptional
tests. No sampling conditioned on a successful signature or presentation.
The verifier nonce law and the initial logical table are unrestricted. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

private theorem factor {A B : Type} (draw : ProbComp A) (next : A → ProbComp B)
    (bad : A → Prop) (pass : B → Prop) (ε : ℝ≥0∞)
    (yes : ∀ a, ¬ bad a → Pr{let z ← next a}[pass z] = ε)
    (no : ∀ a, bad a → Pr{let z ← next a}[pass z] = 0) :
    Pr{let y ← draw >>= next}[pass y] =
      (1 - Pr{let a ← draw}[bad a]) * ε := by
  classical
  rw [← prEvent_not_eq_one_sub,prEvent_bind_eq_tsum,prEvent_eq_tsum_ite draw (fun a => ¬bad a),
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  by_cases h : bad a
  · simp [no a h,h]
  · simp [yes a h,h]

private theorem constant {A B : Type} (draw : ProbComp A) (next : A → ProbComp B)
    (pass : B → Prop) (ε : ℝ≥0∞)
    (yes : ∀ a, Pr{let z ← next a}[pass z] = ε) :
    Pr{let y ← draw >>= next}[pass y] = ε := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [yes]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (x : BLSScalar)

include cyclic in
theorem guard_exact (base : p.holderBase ≠ 0) :
    Pr{let r ← draws d}[keep p w r.t r.rho = true] = (1 - fee) ^ 2 := by
  unfold draws
  rw [pow_two]
  refine (factor _ _ (fun rho => w.value • p.pg.Y0 + rho • p.pg.Y1 = 0)
    _ (1-fee) ?_ ?_).trans ?_
  · intro rho hc
    refine (factor _ _ (fun b => (w.holder + b) • p.holderBase = 0)
      _ 1 ?_ ?_).trans ?_
    · intro b hb
      apply prEvent_eq_one_of_forall_mem_support
      intro r hr
      simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
      obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := hr
      exact decide_eq_true ⟨hb,hc⟩
    · intro b hb
      rw [prEvent_eq_zero_iff]
      intro r hr good
      simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
      obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := hr
      exact (of_decide_eq_true good).1 hb
    · rw [holder_loss p w base,mul_one]
  · intro rho hc
    rw [prEvent_eq_zero_iff]
    intro r hr good
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := hr
    exact (of_decide_eq_true good).2 hc
  · rw [commitment_loss p cyclic w]

variable [DecidableEq Address] (start : Table)

theorem wallet_exact (ok : Ready p d w x) :
    Pr{let z ← threeRead p d n hash cyclic w start}[Accepted p d n hash x z] =
      (1 - fee) ^ 2 := by
  unfold threeRead
  refine (factor (draws d) (readPacket p d n hash cyclic w start)
      (fun r => ¬ keep p w r.t r.rho = true) _ 1 ?_ ?_).trans ?_
  · intro r hr
    apply prEvent_eq_one_of_forall_mem_support
    intro z hz
    exact (succeeds_iff p d n hash cyclic w x r start ok hz).mpr (not_not.mp hr)
  · intro r hr
    rw [prEvent_eq_zero_iff]
    intro z hz
    exact mt (succeeds_iff p d n hash cyclic w x r start ok hz).mp hr
  · rw [mul_one,prEvent_not_eq_one_sub,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (prEvent_le_one _),
      guard_exact p d cyclic w ok.issued.holderBase]

variable {Raw : Type} (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h v : BLSScalar) (nonce : ProbComp PluginNonce)
    (setup : Setup p x) (ok : Admissible p d policy m pk h v)
include setup ok

theorem success_exact :
    Pr{let z ← trial p d hash cyclic x policy m pk h nonce start}[
      Success p d hash x policy m pk z] = (1 - fee) ^ 3 := by
  unfold trial
  refine (factor _ _ (fun e => issue p x policy m pk e = none) _
    ((1-fee)^2) ?_ ?_).trans ?_
  · intro e hs
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hs
    have ready := (ready_of_issue p d x policy m pk h v setup ok e ha).2
    have log := (exact_entry p x policy m pk e ha).2
    rw [ha]
    simp only [afterIssue]
    apply constant
    intro n
    rw [prEvent_map]
    refine (prEvent_congr _ _ _ (fun z => ?_)).trans
      (wallet_exact p d n hash cyclic _ x start ready)
    refine ⟨?_,recorded_success p d hash x policy m pk a n z log⟩
    rintro ⟨_,k,_,_,hk,yes,_⟩
    have eq : n = k := Option.some.inj hk
    subst k
    exact yes
  · intro e he
    rw [he]
    simp [Success,stopped]
  · rw [issue_loss p d x policy m pk h v setup ok]
    exact (pow_succ' _ 2).symm

theorem failure_exact :
    Pr{let z ← trial p d hash cyclic x policy m pk h nonce start}[
      ¬ Success p d hash x policy m pk z] = 1 - (1 - fee) ^ 3 := by
  rw [prEvent_not_eq_one_sub,success_exact p d hash cyclic x start policy m pk h v nonce setup ok]

end DeviceBinding.SharpDate.Honest

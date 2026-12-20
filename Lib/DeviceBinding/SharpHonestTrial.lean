-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestIssue

/-! One raw request with fresh signing exponent. Signing takes only
the public holder point. A refusal retains the empty log and initial
cache and stops before the nonce. Successful signing is logged even
when the wallet subsequently aborts. The issuer secret is absent from
the wallet, including its response to a sampled nonce. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

structure Trial (Raw : Type) where
  log : List (Entry Raw)
  nonce : Option PluginNonce
  result : Result

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

/-- A decision only when a packet was released. The verifier uses the
post-attempt cache. Acceptance below additionally checks that all three
queried cells are present, independent of any fallback. -/
def decision (z : Trial Raw) : Option Bool := do
  let n ← z.nonce
  let o ← z.result.1
  pure (verify p d n hash (total z.result.2) x o)

def recorded (a : Entry Raw) (n : PluginNonce) (z : Result) : Trial Raw :=
  ⟨[a],some n,z⟩

def stopped : Trial Raw := ⟨[],none,(none,start)⟩

def Success (z : Trial Raw) : Prop :=
  ∃ a n, z.log = [a] ∧ Logged p x policy m pk a ∧ z.nonce = some n ∧
    Accepted p d n hash x z.result ∧ decision p d hash x z = some true

theorem recorded_success (a : Entry Raw) (n : PluginNonce) (z : Result)
    (log : Logged p x policy m pk a)
    (pass : Accepted p d n hash x z) :
    Success p d hash x policy m pk (recorded a n z) := by
  refine ⟨a,n,rfl,log,rfl,pass,?_⟩
  obtain ⟨o,ho,_,ok⟩ := pass
  simp [decision,recorded,ho,ok _ (total_extends z.2)]

variable [DecidableEq Address]

noncomputable def afterIssue (a : Entry Raw) : ProbComp (Trial Raw) := do
  let n ← nonce
  recorded a n <$> threeRead p d n hash cyclic (credential h a.input a.reply) start

noncomputable def trial : ProbComp (Trial Raw) := do
  let e ← $ᵗ BLSScalar
  match issue p x policy m pk e with
  | none => pure (stopped start)
  | some a => afterIssue p d hash cyclic h nonce start a

/-- All outcomes of the actual call, including refused issuance and
pre-read abort with a successful issuance already on the log. -/
theorem history {z : Trial Raw}
    (hz : z ∈ support (trial p d hash cyclic x policy m pk h nonce start)) :
    Preserves start z.result.2 ∧
    ∃ e, (issue p x policy m pk e = none ∧ z = stopped start) ∨
      ∃ a n, issue p x policy m pk e = some a ∧ Logged p x policy m pk a ∧
        n ∈ support nonce ∧ z = recorded a n z.result ∧
        ∃ r ∈ support (draws d),
          let w := credential h a.input a.reply
          if keep p w r.t r.rho then
            ∀ H, Extends z.result.2 H →
              z.result.1 = some (wallet p d n hash H cyclic w r.t r.rho r.tape)
          else z.result = (none,start) := by
  rw [trial,mem_support_bind_iff] at hz
  obtain ⟨e,_,step⟩ := hz
  cases hs : issue p x policy m pk e with
  | none =>
    simp only [hs,support_pure,Set.mem_singleton_iff] at step
    subst z
    exact ⟨fun _ _ ha => ha,e,.inl ⟨hs,rfl⟩⟩
  | some a =>
    simp only [hs,afterIssue,mem_support_bind_iff,support_map] at step
    obtain ⟨n,hn,z,hz,rfl⟩ := step
    rw [threeRead,mem_support_bind_iff] at hz
    obtain ⟨r,hr,hz⟩ := hz
    obtain ⟨old,_,act⟩ := read_support p d n hash cyclic (credential h a.input a.reply)
      r start hz
    refine ⟨old,e,.inr ⟨a,n,hs,(exact_entry _ _ _ _ _ _ hs).2,hn,rfl,r,hr,?_⟩⟩
    dsimp only [recorded]
    split at act
    · rename_i keep'
      rw [ite_eq_left keep']
      exact act.2
    · rename_i keep'
      rw [ite_eq_right keep']
      exact act

variable (v : BLSScalar)
    (setup : Setup p x) (ok : Admissible p d policy m pk h v)
include setup ok

theorem after_issue_loss (e : BLSScalar) {a : Entry Raw}
    (signed : issue p x policy m pk e = some a) :
    Pr{let z ← afterIssue p d hash cyclic h nonce start a}[¬ Success p d hash x policy m pk z] ≤ fee + fee := by
  have ready := (ready_of_issue p d x policy m pk h v setup ok e signed).2
  have log := (exact_entry p x policy m pk e signed).2
  unfold afterIssue
  apply prEvent_bind_le_of_forall_le
  intro n
  rw [prEvent_map]
  refine le_trans ?_ (reliability p d n hash cyclic _ x start ready)
  exact prEvent_mono _ _ _ (fun z hz pass =>
    hz (recorded_success p d hash x policy m pk a n z log pass))

/-- The probability includes every signing exponent, every nonce after
issuance and every attempted wallet tape. There is no retry or conditioning
on a nonzero draw, except that the two rerandomizers are sampled as units. -/
theorem completeness :
    Pr{let z ← trial p d hash cyclic x policy m pk h nonce start}[¬ Success p d hash x policy m pk z] ≤ 3 / (blsOrder : ℝ≥0∞) := by
  unfold trial
  have bound : fee + (fee + fee) = 3 / (blsOrder : ℝ≥0∞) := by
    rw [div_eq_mul_inv,← show (1 : ℝ≥0∞) + (1 + 1) = 3 by norm_num,add_mul,add_mul,one_mul]
    rfl
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun e => issue p x policy m pk e = none) _ (ε := fee + fee) ?_).trans_eq ?_
  · intro e _ hs
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hs
    rw [ha]
    exact after_issue_loss p d hash cyclic x policy m pk h nonce start v setup ok e ha
  · rw [issue_loss p d x policy m pk h v setup ok,bound]

end DeviceBinding.SharpDate.Honest

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecIssue
import DeviceBinding.SharpVecSupport

/-! One raw request with fresh signing exponent. Signing takes only
the public holder point. A refusal retains the empty log and initial
cache and stops before the nonce. Successful signing is logged even
when the wallet subsequently aborts. The issuer secret is absent from
the wallet, including its response to a sampled nonce. -/

namespace DeviceBinding.SharpVec.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

structure Trial (L N D : ℕ) (Raw : Type) where
  log : List (Entry L Raw)
  nonce : Option PluginNonce
  result : Result L N D

variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (m : Fin L → Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table L N D)

/-- A decision only when a packet was released. The verifier uses the
post-attempt cache. Acceptance below additionally checks that all three
queried cells are present, independent of any fallback. -/
def decision (z : Trial L N D Raw) : Option Bool := do
  let n ← z.nonce
  let o ← z.result.1
  pure (verify p n hash (total z.result.2) x o)

def recorded (a : Entry L Raw) (n : PluginNonce) (z : Result L N D) : Trial L N D Raw :=
  ⟨[a],some n,z⟩

def stopped : Trial L N D Raw := ⟨[],none,(none,start)⟩

def Success (z : Trial L N D Raw) : Prop :=
  ∃ a n, z.log = [a] ∧ Logged p x policy m pk a ∧ z.nonce = some n ∧
    Accepted p n hash x z.result ∧ decision p hash x z = some true

theorem recorded_success (a : Entry L Raw) (n : PluginNonce) (z : Result L N D)
    (log : Logged p x policy m pk a)
    (pass : Accepted p n hash x z) :
    Success p hash x policy m pk (recorded a n z) := by
  refine ⟨a,n,rfl,log,rfl,pass,?_⟩
  obtain ⟨o,ho,_,ok⟩ := pass
  simp [decision,recorded,ho,ok _ (total_extends z.2)]

variable [DecidableEq (Address L N D)]

noncomputable def afterIssue (a : Entry L Raw) : ProbComp (Trial L N D Raw) := do
  let n ← nonce
  recorded a n <$> threeRead p n hash cyclic (credential h a.input a.reply) start

noncomputable def trial : ProbComp (Trial L N D Raw) := do
  let e ← $ᵗ BLSScalar
  match issue p x policy m pk e with
  | none => pure (stopped start)
  | some a => afterIssue p hash cyclic h nonce start a

/-- All outcomes of the actual call, including refused issuance and
pre-read abort with a successful issuance already on the log. -/
theorem history {z : Trial L N D Raw}
    (hz : z ∈ support (trial p hash cyclic x policy m pk h nonce start)) :
    Preserves start z.result.2 ∧
    ∃ e, (issue p x policy m pk e = none ∧ z = stopped start) ∨
      ∃ a n, issue p x policy m pk e = some a ∧ Logged p x policy m pk a ∧
        n ∈ support nonce ∧ z = recorded a n z.result ∧
        ∃ r ∈ support (draws p),
          let w := credential h a.input a.reply
          if keep p w r.t r.rho then
            ∀ H, Extends z.result.2 H →
              z.result.1 = some (wallet p n hash cyclic w r H)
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
    obtain ⟨old,_,act⟩ := read_support p n hash cyclic (credential h a.input a.reply)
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

end DeviceBinding.SharpVec.Honest

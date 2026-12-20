-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecCommonClient

/-! Two genuine signing calls and either wallet. Reaching the nonce
requires both successful rows. A release must have a packet and true
keyed verdict. No cache or nonce law is excluded. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee cancellation)
open SharpDate.Honest.Online.Common (gated_rate)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Raw : Type}

def ReachedWith (test : Privacy.Full L N D → Prop) (z : View L N D Raw) : Prop :=
  z.1.log.length = 2 ∧ match z.2 with
    | none => False
    | some (_,shown) => test shown

def Passed (z : Privacy.Full L N D) : Prop :=
  z.1.2.1 ≠ none ∧ z.2 = some true

private theorem average {A B : Type} (src : ProbComp A) (next : A → ProbComp B)
    (test : B → Prop) (value : ℝ≥0∞)
    (law : ∀ a, Pr{let b ← next a}[test b] = value) :
    Pr{let b ← src >>= next}[test b] = value := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

variable (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Table L N D)
    [DecidableEq (Address L N D)]

theorem wallet_probability (n : PluginNonce) (w : Credential L) (ok : Ready p w x) :
    Pr{let z ← Privacy.observed p n hash cyclic w x initial}[Passed z] =
      (1 - fee) ^ (N + 1) := by
  have law := wallet_exact p n hash cyclic w x initial ok
  rw [← Privacy.forget p n hash cyclic w initial,prEvent_map] at law
  rw [Privacy.observed,prEvent_map]
  refine Eq.trans ?_ law
  refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
  rw [Privacy.score_release p n hash cyclic w x initial ok hz]
  have h : z.2 ∈ support (threeRead p n hash cyclic w initial) := by
    rw [← Privacy.forget p n hash cyclic w initial,support_map]
    exact ⟨z,hz,rfl⟩
  rw [← (release_iff p n hash cyclic w x initial ok h).2.1]
  cases cmp : z.2.1 <;> simp [Passed,Privacy.reported,cmp]

omit [DecidableEq (Address L N D)] in
theorem after_signing {A : Type} (setup : Setup p x)
    (ok : Cleared p policy i) (next : BLSScalar → ProbComp A)
    (test : A → Prop) (ε : ℝ≥0∞)
    (yes : ∀ e a, issue p x policy i.raw i.point e = some a →
      Pr{let z ← next e}[test z] = ε)
    (no : ∀ e, issue p x policy i.raw i.point e = none → Pr{let z ← next e}[test z] = 0) :
    Pr{let z ← ($ᵗ BLSScalar) >>= next}[test z] = (1 - fee) * ε := by
  have iff := issue_iff p x policy i.raw i.point i.scalar setup ok
  refine (gated_rate _ _ (fun e => ¬ x + e = 0) _ ε ?_ ?_).trans ?_
  · intro e good
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (mt (iff e).mp good)
    exact yes e a ha
  · intro e bad
    exact no e ((iff e).mpr (not_not.mp bad))
  · rw [prEvent_not_eq_one_sub,cancellation]

local notation "Run" => real p hash cyclic x policy i j nonce initial
variable (setup : Setup p x)
    (left : Cleared p policy i) (right : Cleared p policy j) (side : Bool)

include setup left right

theorem reach_rate (test : Privacy.Full L N D → Prop) (ε : ℝ≥0∞)
    (law : ∀ n w, Ready p w x →
      Pr{let z ← Privacy.observed p n hash cyclic w x initial}[test z] = ε) :
    Pr{let z ← Run side}[ReachedWith test z] = (1 - fee) ^ 2 * ε := by
  rw [real_law,pow_two,mul_assoc]
  refine after_signing p x policy i setup left _ _ _ ?_ ?_
  · intro e a ha
    refine after_signing p x policy j setup right _ _ _ ?_ ?_
    · intro f b hb
      obtain ⟨_,ui,wi⟩ := row_ready p x policy setup i left e ha
      obtain ⟨_,uj,wj⟩ := row_ready p x policy setup j right f hb
      rw [both p hash cyclic x policy i j nonce initial side e f a b ha hb ui uj]
      apply average
      intro n
      rw [prEvent_map]
      have ready : Ready p (choose (signedRow i a) (signedRow j b) side) x := by
        cases side
        · exact wi
        · exact wj
      refine Eq.trans ?_ (law n _ ready)
      apply prEvent_congr
      intro z
      simp [ReachedWith,evidence,ledger_log,ha,hb]
    · intro f hf
      rw [refusal p hash cyclic x policy i j nonce initial side e f (.inr hf)]
      simp [ReachedWith]
  · intro e he
    apply average
    intro f
    rw [refusal p hash cyclic x policy i j nonce initial side e f (.inl he)]
    simp [ReachedWith]

theorem live_rates :
    Pr{let z ← Run side}[ReachedWith (fun _ => True) z] = (1 - fee) ^ 2 ∧
    Pr{let z ← Run side}[ReachedWith Passed z] = (1 - fee) ^ (N + 3) := by
  constructor
  · simpa only [mul_one] using reach_rate p hash cyclic x policy i j nonce initial
      setup left right side (fun _ => True) 1 (fun _ _ _ => by simp)
  · rw [reach_rate p hash cyclic x policy i j nonce initial setup left right side
      Passed _ (wallet_probability p hash cyclic x initial),← pow_add]
    rw [show 2 + (N + 1) = N + 3 by omega]

end DeviceBinding.SharpVec.Honest.Online.Common

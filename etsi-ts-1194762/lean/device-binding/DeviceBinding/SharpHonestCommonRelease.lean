-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommonSampled

/-! Probability of reaching the common wallet and of releasing an
accepted packet. The log must contain two actual successes. No unsigned
or unsuccessful branch is counted. The cache and all stops remain part
of the original two-call observation. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

open ENNReal

variable {Raw : Type}

def ReachedWith (test : Privacy.Full → Prop) (z : View Raw) : Prop :=
  z.1.log.length = 2 ∧ match z.2 with
    | none => False
    | some (_,shown) => test shown

def Passed (z : Privacy.Full) : Prop := z.1.2.1 ≠ none ∧ z.2 = some true

private theorem average {A B : Type} (draw : ProbComp A) (next : A → ProbComp B)
    (test : B → Prop) (ε : ℝ≥0∞)
    (law : ∀ a, Pr{let z ← next a}[test z] = ε) :
    Pr{let z ← draw >>= next}[test z] = ε := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table)
    [DecidableEq Address]

theorem wallet_probability (n : PluginNonce) (w : Credential) (ok : Ready p d w x) :
    Pr{let z ← Privacy.observed p d n hash cyclic w x initial}[Passed z] =
      (1 - fee) ^ 2 := by
  have law := wallet_exact p d n hash cyclic w x initial ok
  rw [← Privacy.forget p d n hash cyclic w initial,prEvent_map] at law
  rw [Privacy.observed,prEvent_map]
  refine Eq.trans ?_ law
  refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
  simp only [Privacy.withFront,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨r,_,y,hy,rfl⟩ := hz
  constructor
  · intro pass
    apply (succeeds_iff p d n hash cyclic w x r initial ok hy).mpr
    by_contra fail
    have act := (read_support p d n hash cyclic w r initial hy).2.2
    rw [ite_eq_right fail] at act
    exact pass.1 (congrArg Prod.fst act)
  · rintro ⟨o,ho,_,yes⟩
    change y.1 = some o at ho
    simp [Passed,Privacy.scored,ho,yes _ (total_extends y.2)]

local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "C" => onCoins p d hash cyclic x policy i j nonce initial
local notation "L" => real p d hash cyclic x policy i j nonce initial

omit [DecidableEq Address] in
private theorem after_signing {A : Type} (setup : Setup p x)
    (ok : Cleared p d policy i) (next : BLSScalar → ProbComp A)
    (test : A → Prop) (ε : ℝ≥0∞)
    (yes : ∀ e a, I e = some a → Pr{let z ← next e}[test z] = ε)
    (no : ∀ e, I e = none → Pr{let z ← next e}[test z] = 0) :
    Pr{let z ← ($ᵗ BLSScalar) >>= next}[test z] = (1 - fee) * ε := by
  classical
  obtain ⟨v,hv⟩ := ok
  rw [← issue_loss p d x policy i.raw i.point i.scalar v setup hv,
    ← prEvent_not_eq_one_sub,prEvent_bind_eq_tsum,
    prEvent_eq_tsum_ite _ (fun e => ¬ I e = none),← ENNReal.tsum_mul_right]
  refine tsum_congr fun e => ?_
  cases he : I e with
  | none => rw [no e he]; simp only [not_true_eq_false,ite_false,mul_zero,zero_mul]
  | some a => rw [yes e a he]; simp only [Option.some_ne_none,not_false_eq_true,ite_true]

variable (setup : Setup p x) (left : Cleared p d policy i)
    (right : Cleared p d policy j) (side : Bool)

include setup left right

theorem reach_rate (test : Privacy.Full → Prop) (ε : ℝ≥0∞)
    (law : ∀ n w, Ready p d w x →
      Pr{let z ← Privacy.observed p d n hash cyclic w x initial}[test z] = ε) :
    Pr{let z ← L side}[ReachedWith test z] = (1 - fee) ^ 2 * ε := by
  rw [real_law,pow_two,mul_assoc]
  refine after_signing p d x policy i setup left _ _ _ ?_ ?_
  · intro e a ha
    refine after_signing p d x policy j setup right _ _ _ ?_ ?_
    · intro f b hb
      obtain ⟨_,ui,wi⟩ := row_ready p d x policy setup i left e ha
      obtain ⟨_,uj,wj⟩ := row_ready p d x policy setup j right f hb
      rw [both p d hash cyclic x policy i j nonce initial side e f a b ha hb ui uj]
      apply average
      intro n
      rw [prEvent_map]
      have ready : Ready p d (choose (signedRow i a) (signedRow j b) side) x := by
        cases side
        · exact wi
        · exact wj
      refine Eq.trans ?_ (law n _ ready)
      apply prEvent_congr
      intro z
      simp [ReachedWith,evidence,ledger_log,ha,hb]
    · intro f hf
      rw [refusal p d hash cyclic x policy i j nonce initial side e f (.inr hf)]
      simp [ReachedWith]
  · intro e he
    apply average
    intro f
    rw [refusal p d hash cyclic x policy i j nonce initial side e f (.inl he)]
    simp [ReachedWith]

theorem live_rates :
    Pr{let z ← L side}[ReachedWith (fun _ => True) z] = (1 - fee) ^ 2 ∧
    Pr{let z ← L side}[ReachedWith Passed z] = (1 - fee) ^ 4 := by
  constructor
  · simpa only [mul_one] using reach_rate p d hash cyclic x policy i j nonce initial
      setup left right side (fun _ => True) 1 (fun _ _ _ => by simp)
  · exact (reach_rate p d hash cyclic x policy i j nonce initial setup left right side
      Passed _ (wallet_probability p d hash cyclic x initial)).trans
      (pow_add (1-fee) 2 2).symm

omit setup left right

open Privacy.Sampled (Scope Inputs good)

variable (s : Scope) (R : Registration Raw) (l t : Inputs Raw)
    (admission : ∀ q, R.Installed q → good s R l q ∧ good s R t q)

include admission

theorem sampled_rates :
    Pr{let z ← sampled s R l t side}[ReachedWith (fun _ => True) z] = (1 - fee) ^ 2 ∧
    Pr{let z ← sampled s R l t side}[ReachedWith Passed z] = (1 - fee) ^ 4 := by
  have rates (k : BLSScalarˣ) :
      Pr{let z ← atKey s R l t side k}[ReachedWith (fun _ => True) z] = (1 - fee) ^ 2 ∧
      Pr{let z ← atKey s R l t side k}[ReachedWith Passed z] = (1 - fee) ^ 4 := by
    let q := R.parameters k
    obtain ⟨hl,ht⟩ := admission q (R.installed k)
    exact live_rates q (s.range q) s.hash R.cyclic k (R.policy q) (holderAt l q) (holderAt t q)
      (s.nonce q) (s.prior q) (R.setup k) hl ht side
  rw [sampled_law]
  exact ⟨average _ _ _ _ (fun k => (rates k).1),average _ _ _ _ (fun k => (rates k).2)⟩


end DeviceBinding.SharpDate.Honest.Online.Common

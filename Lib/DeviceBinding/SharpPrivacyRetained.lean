-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyCoin

/-! Secret scalar and signing coin visible to the observer in the
one-call experiment. The simulator samples its own coin and evaluates
refusal using public points. Real and simulated observations erase the
issuance inputs, credential tag and issuer log. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Trial Table)
open Honest.Online (Plan Registration)

namespace Sampled

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

def coinPublish (p : Parameters) (z : BLSScalar × PublicTrial) :
    BLSScalar × Published := (z.1,publish s p z.2)

variable [DecidableEq Address]

noncomputable def coinAt (k : BLSScalarˣ) : ProbComp (BLSScalar × Published) :=
  let p := R.parameters k
  coinPublish s p <$> ((fun z => (Coin.read k z,view p (s.range p) s.hash k z)) <$>
    R.atKey (plan s i) k)

noncomputable def coinReal : ProbComp (BLSScalarˣ × BLSScalar × Published) :=
  (fun z => (z.1,Coin.read z.1 (Honest.Online.attach z.2),fromClient s R z)) <$>
    R.sampled (R.holderClient (plan s i))

noncomputable def coinSimAt (issuer : BlsG1) : ProbComp (BLSScalar × Published) :=
  let p := R.forIssuer issuer
  coinPublish s p <$> (($ᵗ BLSScalar) >>= fun e => Prod.mk e <$>
    Coin.simulate p (s.range p) s.hash R.cyclic (s.nonce p) (s.prior p) e)

noncomputable def coinSimulated : ProbComp (BLSScalarˣ × BLSScalar × Published) := do
  let k ← Honest.Online.keys
  Prod.mk k <$> coinSimAt s R (R.parameters k).issuer

theorem coinReal_law :
    coinReal s R i =
      (Honest.Online.keys >>= fun k => Prod.mk k <$> coinAt s R i k) := by
  have E := congrArg (fun q : ProbComp (BLSScalarˣ × Trial Raw) =>
    (fun z => (z.1,Coin.read z.1 z.2,fromTrial s R z.1 z.2)) <$> q)
      (R.sampled_law (plan s i))
  simp only [Functor.map_map,map_bind] at E
  unfold coinAt
  simp only [Functor.map_map]
  exact E

theorem forget_coin :
    (fun z => (z.1,z.2.2)) <$> coinReal s R i = keyReal s R i := by
  rw [coinReal,Functor.map_map]
  rfl

noncomputable def drawAt (k : BLSScalarˣ) (e : BLSScalar) : ProbComp PublicTrial :=
  let p := R.parameters k
  view p (s.range p) s.hash k <$>
    attempt p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
      (i.point p) (i.holder p) (s.nonce p) (s.prior p) e

/-- Identify the projection of the log with the actual uniform signing
coin paired with the same attempt, including the empty-log outcome. -/
theorem coinAt_law (k : BLSScalarˣ) (ok : good s R i (R.parameters k)) :
    coinAt s R i k =
      coinPublish s (R.parameters k) <$>
        (($ᵗ BLSScalar) >>= fun e => Prod.mk e <$> drawAt s R i k e) := by
  let p := R.parameters k
  obtain ⟨v,hv⟩ := ok
  exact congrArg (fun q => coinPublish s p <$> q)
    (Coin.retain_coin p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
      (i.point p) (i.holder p) v (s.nonce p) (s.prior p) (R.setup k) hv)

theorem coin_bound (m : ℕ) (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (size : limited s m (R.parameters k)) :
    tv (coinAt s R i k) (coinSimAt s R (R.parameters k).issuer) ≤ rate m := by
  let p := R.parameters k
  rw [coinAt_law s R i k ok]
  obtain ⟨v,hv⟩ := ok
  obtain ⟨prior,cover,cap⟩ := size
  refine (Independent.distance_map (coinPublish s p) _ _).trans ?_
  refine retain_draw _ (drawAt s R i k)
    (Coin.simulate p (s.range p) s.hash R.cyclic (s.nonce p) (s.prior p)) _ (fun e => ?_)
  exact (Coin.simulate_one p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
    (i.point p) (i.holder p) v (s.nonce p) (s.prior p) prior
    (R.setup k) hv cover e).trans (cubicAllowance_le _ _ cap)

theorem coin_bound_two (m : ℕ) (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (ok' : good s R j (R.parameters k)) (size : limited s m (R.parameters k)) :
    tv (coinAt s R i k) (coinAt s R j k) ≤ rate m := by
  let p := R.parameters k
  rw [coinAt_law s R i k ok,coinAt_law s R j k ok']
  obtain ⟨v,hv⟩ := ok
  obtain ⟨v',hv'⟩ := ok'
  obtain ⟨prior,cover,cap⟩ := size
  refine (Independent.distance_map (coinPublish s p) _ _).trans ?_
  refine retain_draw _ (drawAt s R i k) (drawAt s R j k) _ (fun e => ?_)
  exact (Coin.compare_one p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
    (i.point p) (i.holder p) v (s.nonce p) (s.prior p) prior
    (j.raw p) (j.point p) (j.holder p) v' (R.setup k) hv hv' cover e).trans
      (cubicAllowance_le _ _ cap)

theorem coin_privacy (m : ℕ)
    (enough : ∀ p, R.Installed p → good s R i p ∧ limited s m p) :
    tv (coinReal s R i) (coinSimulated s R) ≤ rate m := by
  rw [coinReal_law,coinSimulated]
  refine retain_draw _ (coinAt s R i) (fun k => coinSimAt s R (R.parameters k).issuer)
    _ (fun k => ?_)
  obtain ⟨ok,cap⟩ := enough _ (R.installed k)
  exact coin_bound s R i m k ok cap

theorem coin_two (m : ℕ)
    (enough : ∀ p, R.Installed p → good s R i p ∧ good s R j p ∧ limited s m p) :
    tv (coinReal s R i) (coinReal s R j) ≤ rate m := by
  rw [coinReal_law,coinReal_law]
  refine retain_draw _ _ _ _ (fun k => ?_)
  obtain ⟨ok,ok',cap⟩ := enough _ (R.installed k)
  exact coin_bound_two s R i j m k ok ok' cap

theorem coin_fresh (ok : ∀ p, R.Installed p → good s R i p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    coinReal s R i =ᵈ coinSimulated s R :=
  eq_of_zero ((coin_privacy s R i 0 fun p hp =>
    ⟨ok p hp,empty_limit s p (empty p hp)⟩).trans_eq rate_zero)

theorem coin_fresh_two (ok : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    coinReal s R i =ᵈ coinReal s R j :=
  (coin_fresh s R i (fun p hp => (ok p hp).1) empty).trans
    (coin_fresh s R j (fun p hp => (ok p hp).2) empty).symm

end Sampled

end DeviceBinding.SharpDate.Privacy

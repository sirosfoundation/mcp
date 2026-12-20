-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyExact
import DeviceBinding.SharpPrivacyRetained

/-! Exact one-show distance retaining the issuer scalar and signing
coin. The previous public simulator uses its public refusal test.
The distinguishing event still only consults the public observation.
No signing inputs, tag or log are included. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Trial Table Setup Admissible)

namespace Exact

open Sampled
open Honest.Online (Registration)

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i : Inputs Raw)
    [DecidableEq Address]

private theorem public_coin (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)
    (setup : Setup p x) (e : BLSScalar) :
    Coin.simulate p d hash cyclic nonce start e =
      onCoin nonce start (fun n => priorFull p d n hash cyclic start) (x + e) := by
  unfold Coin.simulate onCoin
  simp only [Coin.public_test p x setup e]

theorem coin_draw (k : BLSScalarˣ) (ok : good s R i (R.parameters k)) (e : BLSScalar) :
    let p := R.parameters k
    Charge (contact p (s.range p) s.hash (s.prior p))
      (drawAt s R i k e)
      (Coin.simulate p (s.range p) s.hash R.cyclic (s.nonce p) (s.prior p) e) := by
  let p := R.parameters k
  obtain ⟨v,hv⟩ := ok
  have E := at_draw p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
    (i.point p) (i.holder p) v (s.nonce p) (s.prior p) (R.setup k) hv e
  dsimp only
  rw [public_coin p (s.range p) s.hash R.cyclic k (s.nonce p) (s.prior p) (R.setup k) e]
  exact E

theorem coin_key (k : BLSScalarˣ) (ok : good s R i (R.parameters k)) :
    Charge (fun z => detected s z.2)
      (coinAt s R i k) (coinSimAt s R (R.parameters k).issuer) := by
  let p := R.parameters k
  let seen := fun z : BLSScalar × PublicTrial => contact p (s.range p) s.hash (s.prior p) z.2
  rw [coinAt_law s R i k ok,coinSimAt]
  refine Charge.post (test := seen) ?_ (coinPublish s p) _ (fun _ => Iff.rfl)
  refine Charge.bind ($ᵗ BLSScalar) _ _ (fun e => ?_)
  exact (coin_draw s R i k ok e).post (Prod.mk e) seen (fun _ => Iff.rfl)

theorem coin_show (ok : ∀ p, R.Installed p → good s R i p) :
    Charge (fun z => detected s z.2.2) (coinReal s R i) (coinSimulated s R) := by
  rw [coinReal_law,coinSimulated]
  refine Charge.bind Honest.Online.keys _ _ (fun k => ?_)
  exact (coin_key s R i k (ok _ (R.installed k))).post (Prod.mk k) _ (fun _ => Iff.rfl)

theorem exact_coin (ok : ∀ p, R.Installed p → good s R i p) :
    tv (coinReal s R i) (coinSimulated s R) =
      Pr{let z ← coinReal s R i}[detected s z.2.2] :=
  (coin_show s R i ok).exact_tv

theorem exact_coin_sampled (ok : ∀ p, R.Installed p → good s R i p) :
    tv (coinReal s R i) (coinSimulated s R) =
      Pr{let z ← R.sampled (R.holderClient (plan s i))}[detected s (fromClient s R z)] := by
  rw [exact_coin s R i ok,coinReal,prEvent_map]

theorem same_distance (ok : ∀ p, R.Installed p → good s R i p) :
    tv (coinReal s R i) (coinSimulated s R) = tv (real s R i) (simulated s R) :=
  (exact_coin_sampled s R i ok).trans (exact_sampled s R i ok).symm

end Exact

end DeviceBinding.SharpDate.Privacy

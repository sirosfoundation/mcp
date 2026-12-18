-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRetained
import DeviceBinding.SharpPrivacyPair

/-! Recover the earlier public simulator by forgetting the signing
coin. Apply both stronger observations to the two-input fixture.
Only the issuer scalar and coin are added. Issuance inputs and tag
remain excluded. The generators here are deliberately related. -/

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

variable {Raw : Type} (s : Scope) (R : Registration Raw) [DecidableEq Address]

theorem forget_sim_at (k : BLSScalarˣ) :
    Prod.snd <$> coinSimAt s R (R.parameters k).issuer =ᵈ
      simulateAt s R (R.parameters k).issuer := by
  let p := R.parameters k
  let src := ($ᵗ BLSScalar) >>= fun e => Prod.mk e <$>
    Coin.simulate p (s.range p) s.hash R.cyclic (s.nonce p) (s.prior p) e
  have E : Prod.snd <$> src =ᵈ
      publicAfter p (s.range p) s.hash R.cyclic (s.nonce p) (s.prior p) := by
    unfold src publicAfter
    rw [map_bind]
    refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addLeft (k : BLSScalar))
      (onCoin (s.nonce p) (s.prior p)
        (fun n => priorFull p (s.range p) n s.hash R.cyclic (s.prior p))))
    refine EvalDistEq.bind_right _ fun e => ?_
    have erase (u : ProbComp PublicTrial) : Prod.snd <$> (Prod.mk e <$> u) = u := by
      rw [Functor.map_map]
      exact id_map _
    rw [erase]
    unfold Coin.simulate onCoin
    simp only [Coin.public_test p k (R.setup k) e]
    exact EvalDistEq.rfl
  change Prod.snd <$> (coinPublish s p <$> src) =ᵈ _
  rw [Functor.map_map]
  have F := E.map (publish s p)
  rw [Functor.map_map] at F
  exact F

theorem forget_sim_coin :
    (fun z => (z.1,z.2.2)) <$> coinSimulated s R =ᵈ keySimulated s R := by
  rw [coinSimulated,map_bind,keySimulated]
  refine EvalDistEq.bind_right _ fun k => ?_
  have F := (forget_sim_at s R k).map (Prod.mk k)
  rw [Functor.map_map] at F ⊢
  exact F

end Sampled

open Sampled

namespace PairTest
variable (b : Fixture.Basis) (hash : Digest) (nonce : Parameters → ProbComp PluginNonce)
    (prior : Parameters → Table) [DecidableEq Address]

local notation "Reg" => registration b
local notation "S" => common hash nonce prior

theorem covered_with_draws (m : ℕ)
    (cap : ∀ p, (Reg).Installed p → limited S m p) :
    tv (coinReal S Reg (first b)) (coinSimulated S Reg) ≤ rate m ∧
    tv (coinReal S Reg (second b)) (coinSimulated S Reg) ≤ rate m ∧
    tv (coinReal S Reg (first b)) (coinReal S Reg (second b)) ≤ rate m := by
  have h := covered b hash nonce prior
  exact ⟨coin_privacy S Reg _ m (fun p hp => ⟨(h p hp).1,cap p hp⟩),
    coin_privacy S Reg _ m (fun p hp => ⟨(h p hp).2,cap p hp⟩),
    coin_two S Reg _ _ m (fun p hp => ⟨(h p hp).1,(h p hp).2,cap p hp⟩)⟩

local notation "Empty" => common hash nonce (fun _ _ => none)

theorem fresh_with_draws :
    (coinReal Empty Reg (first b) =ᵈ coinSimulated Empty Reg) ∧
    (coinReal Empty Reg (second b) =ᵈ coinSimulated Empty Reg) ∧
    (coinReal Empty Reg (first b) =ᵈ coinReal Empty Reg (second b)) := by
  have h := covered b hash nonce (fun _ _ => none)
  exact ⟨coin_fresh Empty Reg _ (fun p hp => (h p hp).1) (fun _ _ => rfl),
    coin_fresh Empty Reg _ (fun p hp => (h p hp).2) (fun _ _ => rfl),
    coin_fresh_two Empty Reg _ _ h (fun _ _ => rfl)⟩

theorem fresh_with_key :
    (keyReal Empty Reg (first b) =ᵈ keySimulated Empty Reg) ∧
    (keyReal Empty Reg (second b) =ᵈ keySimulated Empty Reg) ∧
    (keyReal Empty Reg (first b) =ᵈ keyReal Empty Reg (second b)) := by
  have h := covered b hash nonce (fun _ _ => none)
  exact ⟨key_fresh Empty Reg _ (fun p hp => (h p hp).1) (fun _ _ => rfl),
    key_fresh Empty Reg _ (fun p hp => (h p hp).2) (fun _ _ => rfl),
    key_fresh_two Empty Reg _ _ h (fun _ _ => rfl)⟩

end PairTest

end DeviceBinding.SharpDate.Privacy

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSixHolder

/-! One ordinary keyed signing request. The client reconstructs the
public configuration from the sampled issuer point. No issuer exponent
or log is a wallet argument. Both are retained for challenger scoring.
The nonce is drawn after successful signing. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online
open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

abbrev Outcome := BLSScalarˣ × Trial 6 2 1 BLSScalar
def empty : Table 6 2 1 := fun _ => none

variable [DecidableEq (Address 6 2 1)]

noncomputable def client (R : Registration 6 2 1 BLSScalar) (d : Digest 6 2 1)
    (M : Record) (H : BlsG1) (h : BLSScalar) (draw : ProbComp PluginNonce)
    (q : Config 6 2 1) : OracleComp (SignerSpec 6 BLSScalar) (Visible 6 2 1) :=
  let fixed := R.forIssuer q.issuer
  oneClient fixed (R.policy fixed) d R.cyclic M H h draw empty fixed

theorem calls (R : Registration 6 2 1 BLSScalar) (d : Digest 6 2 1)
    (M : Record) (H : BlsG1) (h : BLSScalar) (draw : ProbComp PluginNonce)
    (q : Config 6 2 1) :
    IsQueryBoundP (client R d M H h draw q) (fun u => u.isRight = true) 1 :=
  one_budget (R.forIssuer q.issuer) _ d R.cyclic M H h draw empty

theorem sampled_at (R : Registration 6 2 1 BLSScalar) (d : Digest 6 2 1)
    (M : Record) (H : BlsG1) (h : BLSScalar) (draw : ProbComp PluginNonce)
    (k : BLSScalarˣ) :
    let q := R.parameters k
    attach <$> Online.challenge q k (R.policy q) (client R d M H h draw) =
      trial q d R.cyclic k (R.policy q) M H h draw empty := by
  dsimp only
  have E := one_law (R.parameters k) k (R.policy (R.parameters k)) d R.cyclic M H h draw empty
  unfold Online.challenge at E ⊢
  simp only [client,Registration.parameters] at E ⊢
  exact E

variable (p : Parameters) (M : Record) (draw : ProbComp PluginNonce)

noncomputable def run : ProbComp Outcome :=
  (fun z => (z.1,attach z.2)) <$> (registration p).sampled
    (client (registration p) (recipe p) M (publicHolder p M) (holder p M) draw)

def passed (z : Outcome) : Prop :=
  Success (install p z.1) (recipe p) z.1 policy M (publicHolder p M) z.2

noncomputable def atKey (k : BLSScalarˣ) :=
  trial (install p k) (recipe p) p.cyclic k policy M (publicHolder p M) (holder p M) draw empty

theorem run_law :
    run p M draw = (do let k ← keys; Prod.mk k <$> atKey p M draw k) := by
  rw [run,Registration.sampled,map_bind]
  refine bind_congr fun k => ?_
  have E := sampled_at (registration p) (recipe p) M (publicHolder p M) (holder p M) draw k
  dsimp only at E ⊢
  rw [Functor.map_map]
  refine Eq.trans ?_ (congrArg (fun z => Prod.mk k <$> z) E)
  rw [Functor.map_map]

theorem price (one : M 1 = 1) (adm : (config p).admits M) :
    Pr{let z ← run p M draw}[passed p M z] = (1 - fee) ^ 4 ∧
    Pr{let z ← run p M draw}[z.2.nonce = none ∧ z.2.log = [] ∧ z.2.result = (none,empty)] = fee := by
  have E (test : Outcome → Prop) (value : ℝ≥0∞)
      (rate : ∀ k, Pr{let y ← atKey p M draw k}[test (k,y)] = value) :
      Pr{let z ← run p M draw}[test z] = value := by
    rw [run_law,prEvent_bind_eq_tsum]
    simp_rw [prEvent_map,rate]
    rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
  constructor
  · apply E
    intro k
    exact success_exact (install p k) (recipe p) p.cyclic k empty policy M (publicHolder p M) (holder p M) draw ((registration p).setup k)
      (admissible p M one adm k)
  · apply E
    intro k
    exact refusal_exact (install p k) (recipe p) p.cyclic k empty policy M (publicHolder p M) (holder p M) draw ((registration p).setup k)
      (admissible p M one adm k)

end DeviceBinding.DateComparison.Six.Sharp

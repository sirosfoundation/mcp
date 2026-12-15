-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateProfile
import DeviceBinding.DateRecomputedPS
import DeviceBinding.DatePmNumbers

/-! # The two applications after issuer-dependent registration

The same raw record is signed by two different algorithms. Use the one
public request computed from each actual key. Each wallet reblinds all
commitments and then computes the digest before making any query.
The BBS bound below covers one attempt after obtaining a signature.
PS uses any nonzero fresh signing scalar. These are pointwise claims at
fixed keys, distinct from changing a sampled-key security experiment. -/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (n : Nonce) (M : Record) (a : BlsG1) (c : BLSScalar)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (sk : PS.Secret BLSScalar 6) (u : BLSScalarˣ)

local notation "K" => PS.publicKey p.bp₂ sk
local notation "B" => bb p n
local notation "P" => pp p K
local notation "S" => input p n M 0
local notation "W" => DatePm.Ordered.witness p n M a c
local notation "Y" => PSDate.Config.issuedHolder P base M sk u
local notation "F" => BbsDate.setting (BbsDate.Config.ports B e) (BbsDate.Config.check B)
local notation "G" => PSDate.Config.setting P e

abbrev BTable := Cache BbsDate.Addresses FieldWord
abbrev PTable (GT : Type) := PSDate.Config.Table GT 6 2 1

variable (σ : BTable) (τ : PTable GT)

local notation "Left" => BbsDate.Config.Single.rebuilt S W (recipeBbs p.digest) σ
local notation "Right" => PSDate.Config.rebuilt P e p.cyclic Y
  (DateRangePortStatement.nonce (BbsDate.Config.Single.ds S)) (recipePs p.digest) τ

theorem decisions (ok : Ready p n K 0 M a c) (prior : Finset BbsDate.Addresses)
    (cover : CoreCover S σ prior) :
    Pr{let z ← recorded F Left}[z.2.1 ≠ some true] ≤
      (prior.card : ℝ≥0∞) / blsOrder + BbsDate.Config.Single.allowance 5 2 ∧
    Pr{let z ← recorded G (packetOf <$> Right)}[z.2.1 ≠ some true] = 0 := by
  refine ⟨bbs_rebuilt_decision S W _ _ e (layout p n M 0) ok.2.2.2.1 prior cover,?_⟩
  exact ps_rebuilt_decision P e p.cyclic Y _ _ _ (signed_ps p n M a c 0 e base sk u ok).2.2

omit [DecidableEq GT] in
theorem privacy (ok : Ready p n K 0 M a c) (sample : IssuerSample BlsG1)
    (valid : sample.Valid p.x) (gen : Function.Surjective fun r : BLSScalar => r • base.val)
    (l : Finset BbsDate.Addresses) (r : Finset (PSDate.Address GT 6 2 1))
    (bl : ∀ i v, (S).named (recipeBbs p.digest) i v → (σ i).isSome → i ∈ l)
    (pr : ∀ i v, (P).named (S).ds.nonce i v → (τ i).isSome → i ∈ r) :
    Session.tv Left ((S).rebuildSim (recipeBbs p.digest) sample σ) ≤
      (l.card : ℝ≥0∞) / blsOrder ∧
    Session.tv Right ((P).rebuildSim e p.cyclic (S).ds.nonce (recipePs p.digest)
      base.val τ K (M ∘ (P).rev)) ≤ (r.card : ℝ≥0∞) / blsOrder := by
  refine ⟨(S).rebuilt_privacy W p.x ok.2.2.2.1 sample valid _ _ l bl,?_⟩
  exact (P).rebuilt_privacy e p.cyclic Y _ _ base.val τ gen
    (signed_ps p n M a c 0 e base sk u ok).2.2 r pr

theorem both :
    ∃ (M : Record) (a : BlsG1) (c : BLSScalar),
      M 1 = 1 ∧ M 2 ≠ M 1 ∧ Ready p n K 0 M a c ∧
      let frm := input p n M 0
      let w₁ := DatePm.Ordered.witness p n M a c
      let w₂ := (P).issuedHolder base M sk u
      Pr{let z ← recorded F (frm.rebuilt w₁ (recipeBbs p.digest) (fun _ => none))}[
        z.2.1 ≠ some true] ≤ (2 ^ 250 : ℝ≥0∞)⁻¹ ∧
      Pr{let z ← recorded G (packetOf <$> (P).rebuilt e p.cyclic w₂ frm.ds.nonce
        (recipePs p.digest) τ)}[z.2.1 ≠ some true] = 0 := by
  obtain ⟨m,A,t,one,diff,ok⟩ := feasible_inputs p n
  obtain ⟨b,ps⟩ := decisions p n m A t e base sk u (fun _ => none) τ (ok _ _) ∅
    (fun _ _ h => nomatch h)
  refine ⟨m,A,t,one,diff,ok _ _,?_,ps⟩
  simp only [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div,zero_add] at b
  exact b.trans ((le_self_add.trans le_add_self).trans (DatePm.six 2 (by decide)))

end DeviceBinding.DateComparison.Six

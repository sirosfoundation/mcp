-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestRegistration
import DeviceBinding.SharpHonestClient

/-! A holder client fixed before sampling the issuer exponent. Its inputs
may vary with the installed public context. The nonce is sampled after a
successful signature, and every refusal and subsequent abort is charged.
The per-issuer premise is raw admissibility, not a successful issuance. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Plan (Raw : Type) where
  range : Parameters → Request
  hash : Digest
  raw : Parameters → Raw
  point : Parameters → BlsG1
  holder : Parameters → BLSScalar
  nonce : Parameters → ProbComp PluginNonce
  prior : Parameters → Table

namespace Registration

variable {Raw : Type} (R : Registration Raw) (plan : Plan Raw)

def Covered (p : Parameters) : Prop :=
  ∃ v, Admissible p (plan.range p) (R.policy p) (plan.raw p)
    (plan.point p) (plan.holder p) v

def Scored (z : BLSScalarˣ × Visible × Log Raw) : Prop :=
  let p := R.parameters z.1
  Success p (plan.range p) plan.hash z.1 (R.policy p) (plan.raw p)
    (plan.point p) (attach z.2)

variable [DecidableEq Address]

/-- The issued public point selects the exact public context, with
no signing secret or log used to construct the client. -/
noncomputable def holderClient (params : Parameters) : OracleComp (SignerSpec Raw) Visible :=
  let p := R.forIssuer params.issuer
  oneClient p (R.policy p) (plan.range p) plan.hash R.cyclic (plan.raw p)
    (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p) p

theorem holder_calls (params : Parameters) :
    IsQueryBoundP (R.holderClient plan params) (fun t => t.isRight = true) 1 :=
  one_budget (R.forIssuer params.issuer) _ _ _ R.cyclic _ _ _ _ _

noncomputable def atKey (key : BLSScalarˣ) : ProbComp (Trial Raw) :=
  let p := R.parameters key
  trial p (plan.range p) plan.hash R.cyclic key (R.policy p) (plan.raw p)
    (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)

theorem online_at (key : BLSScalarˣ) :
    let p := R.parameters key
    attach <$> challenge p key (R.policy p) (R.holderClient plan) = R.atKey plan key := by
  let p := R.parameters key
  exact one_law p key (R.policy p) (plan.range p) plan.hash R.cyclic (plan.raw p)
    (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)

theorem sampled_law :
    (fun z => (z.1,attach z.2)) <$> R.sampled (R.holderClient plan) =
      (do
        let key ← keys
        Prod.mk key <$> R.atKey plan key) := by
  simp only [sampled,map_bind]
  refine bind_congr fun key => ?_
  rw [← R.online_at plan key,Functor.map_map,Functor.map_map]

theorem key_exact (key : BLSScalarˣ) (ok : R.Covered plan (R.parameters key)) :
    let p := R.parameters key
    Pr{let z ← challenge p key (R.policy p) (R.holderClient plan)}[
      R.Scored plan (key,z)] = (1 - fee) ^ 3 := by
  obtain ⟨v,hv⟩ := ok
  let p := R.parameters key
  exact client_success p key (R.policy p) (plan.range p) plan.hash R.cyclic
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)
    v (R.setup key) hv

theorem sampled_exact (coverage : ∀ p, R.Installed p → R.Covered plan p) :
    Pr{let z ← R.sampled (R.holderClient plan)}[R.Scored plan z] =
      (1 - fee) ^ 3 := by
  rw [sampled,prEvent_bind_eq_tsum]
  have each (key : BLSScalarˣ) :
      let p := R.parameters key
      Pr{let z ← Prod.mk key <$> challenge p key (R.policy p) (R.holderClient plan)}[
        R.Scored plan z] = (1 - fee) ^ 3 := by
    dsimp only
    rw [prEvent_map]
    exact R.key_exact plan key (coverage _ (R.installed key))
  simp_rw [each]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

/-- Without universal coverage, the actual probability mass of
registrations missing the raw-input premises suffices as an extra charge. -/
theorem sampled_bound :
    Pr{let z ← R.sampled (R.holderClient plan)}[¬ R.Scored plan z] ≤
      Pr{let key ← keys}[¬ R.Covered plan (R.parameters key)] +
        3 / (blsOrder : ℝ≥0∞) := by
  unfold sampled
  apply prEvent_bind_le_prEvent_add_of_support
  intro key _ ok
  obtain ⟨v,hv⟩ := not_not.mp ok
  let p := R.parameters key
  rw [prEvent_map]
  have bound := completeness p (plan.range p) plan.hash R.cyclic key (R.policy p)
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)
    v (R.setup key) hv
  change Pr{let t ← R.atKey plan key}[¬ Success p (plan.range p) plan.hash key
    (R.policy p) (plan.raw p) (plan.point p) t] ≤ _ at bound
  rw [← R.online_at plan key,prEvent_map] at bound
  exact bound

end Registration

end DeviceBinding.SharpDate.Honest.Online

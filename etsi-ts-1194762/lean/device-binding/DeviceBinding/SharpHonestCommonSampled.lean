-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommonPrivacy
import DeviceBinding.SharpPrivacyFixedPrior
import DeviceBinding.SharpPrivacyRegistration

/-! Exact two-holder comparison on a common prior and a sampled
issuer. The plan selects a common request, nonce law and prior at
the installed public registration. Both ordered requests reach the
real signer, and the issuer view retains both signing attempts. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

open Privacy.Sampled (Scope Inputs good)

variable {Raw : Type} [DecidableEq Address]

section Fixed

variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table)

theorem prior_equality : RowEquality p d hash cyclic x initial :=
  fun n a b ha hb => Privacy.FixedPrior.full_two p d n hash cyclic a initial b x ha hb

theorem fixed_prior (a b : Entry Raw) (n : PluginNonce)
    (ha : Ready p d (signedRow i a) x) (hb : Ready p d (signedRow j b) x) :
    fixed p d hash cyclic x initial i j a b n false =ᵈ
      fixed p d hash cyclic x initial i j a b n true :=
  fixed_equal p d hash cyclic x initial i j a b n
    (prior_equality p d hash cyclic x initial n _ _ ha hb)

theorem real_prior (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j) :
    real p d hash cyclic x policy i j nonce initial false =ᵈ
      real p d hash cyclic x policy i j nonce initial true :=
  real_equal p d hash cyclic x policy i j nonce initial setup left right
    (prior_equality p d hash cyclic x initial)

end Fixed

def holderAt (i : Inputs Raw) (p : Parameters) : Holder Raw :=
  ⟨i.raw p,i.point p,i.holder p⟩

variable (s : Scope) (R : Registration Raw) (i j : Inputs Raw) (side : Bool)

noncomputable def registered (params : Parameters) : OracleComp (SignerSpec Raw) Response :=
  let p := R.forIssuer params.issuer
  client p (s.range p) s.hash R.cyclic (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) (s.prior p) side p

theorem registered_calls (params : Parameters) :
    IsQueryBoundP (registered s R i j side params) (fun t => t.isRight = true) 2 :=
  client_calls (R.forIssuer params.issuer) _ _ R.cyclic _ _ _ _ _ _

noncomputable def sampledLive : ProbComp (BLSScalarˣ × Response × Ledger Raw) := do
  let k ← keys
  let p := R.parameters k
  Prod.mk k <$> (simulateQ (signer p k (R.policy p)) (registered s R i j side p)).run []

theorem sampled_challenge :
    (fun z => let p := R.parameters z.1
              (z.1,z.2.1,successful p z.1 (R.policy p) z.2.2)) <$>
        sampledLive s R i j side =
      R.sampled (registered s R i j side) := by
  simp only [sampledLive,Registration.sampled,challenge,map_bind,Functor.map_map]

noncomputable def sampled : ProbComp (View Raw) :=
  (fun z => let p := R.parameters z.1
            publish p (s.range p) s.hash z.1 (R.policy p) (s.prior p) z.2) <$>
    sampledLive s R i j side

noncomputable def atKey (k : BLSScalarˣ) : ProbComp (View Raw) :=
  let p := R.parameters k
  real p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) (s.prior p) side

theorem sampled_law :
    sampled s R i j side = keys >>= atKey s R i j side := by
  rw [sampled,sampledLive,map_bind]
  refine bind_congr fun k => ?_
  rw [Functor.map_map]
  rfl

theorem sampled_privacy
    (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p) :
    sampled s R i j false =ᵈ sampled s R i j true := by
  rw [sampled_law,sampled_law]
  refine EvalDistEq.bind_right _ fun k => ?_
  let p := R.parameters k
  obtain ⟨left,right⟩ := admission p (R.installed k)
  exact real_prior p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) (s.prior p) (R.setup k) left right


end DeviceBinding.SharpDate.Honest.Online.Common

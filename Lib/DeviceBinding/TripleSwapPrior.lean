-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapCore

namespace DeviceBinding.TripleProfile.Swap
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record Points VectorKey)
open BbsDatePm.Config (cache empty)
open Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

open Session PSDatePm.Config
variable (C : Installed) {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq (PSDatePm.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (w : Holder) (q : PluginNonce) (dg : Points → BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)
    (τ : PTable GT)
local notation "M" => C.toConfig.fullVector w
local notation "L" => C.publish w q
local notation "Trial" => PSDatePm.Config.Result GT 6 2 1 2 BLSScalar
local notation "hit" => (clash τ (Msg := BLSScalar) (k := 2))

/-- On a hit this comparison runs a public stop rule. The real wallet
continues on its existing table. A genuine mask abort changes no PS cell. -/
noncomputable def after (R : Req) (z : Front) : ProbComp Trial :=
  (defaultOn hit (none,τ) ∘ completeView τ ∘ Option.map (C.display e)) <$>
    restore C e dg base R z

theorem stopped (ok : C.Valid e w) (gen : Function.Surjective fun a : BLSScalar => a • base) :
    defaultOn hit (none,τ) <$> C.boundRead e w q dg cyclic τ =ᵈ
      (real C cyclic M q >>= after C e dg base τ L) := by
  have E := (C.variable_censored e w q cyclic τ (C.onTape w dg) ok).map
    (fun v => v.getD (none,τ))
  rw [Functor.map_map,Functor.map_map] at E
  have F : C.freshVarying e w q cyclic (C.onTape w dg) =ᵈ
      Option.map (C.display e) <$> (real C cyclic M q >>= restore C e dg base L) := by
    change C.boundPlay e w q dg cyclic =ᵈ _
    rw [C.boundPlay_law e w q dg cyclic ok]
    exact (coreOnly C e w q dg cyclic base ok gen).map _
  have G := F.map (defaultOn hit (none,τ) ∘ completeView τ)
  rw [Functor.map_map,map_bind] at G
  exact E.trans G

theorem target (ok : C.Valid e w) (gen : Function.Surjective fun a : BLSScalar => a • base)
    (prior : Finset (PSDatePm.Address GT 6 2 1))
    (cover : ∀ d, C.Covers τ q d prior) :
    tv (C.boundRead e w q dg cyclic τ)
      (real C cyclic M q >>= after C e dg base τ L) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  let : MeasurableSpace Trial := ⊤
  unfold tv
  rw [measureETVDist_congr EvalDistEq.rfl (stopped C e w q dg cyclic base τ ok gen).symm]
  refine Eq.trans_le (tv_defaultOn hit _ (none,τ) not_false) ?_
  exact (C.variable_probability e w q cyclic τ (C.onTape w dg) ok).trans_le
    (C.variable_touched e w q cyclic (C.onTape w dg) τ ok.count cover)

theorem noChange (R : Req) :
    after C e dg base τ R none = pure (none,τ) := by
  simp only [after,restore,map_pure]
  rfl

end DeviceBinding.TripleProfile.Swap

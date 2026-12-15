-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapTransfer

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

variable (u : Holder)

noncomputable def masked (R : Req) (z : Front) : ProbComp (Option Trial) :=
  (censor hit ∘ completeView τ ∘ Option.map (C.display e)) <$>
    restore C e dg base R z

theorem marked (ok : C.Valid e w) (gen : Function.Surjective fun a : BLSScalar => a • base) :
    censor hit <$> C.boundRead e w q dg cyclic τ =ᵈ
      (real C cyclic M q >>= masked C e dg base τ L) := by
  have E := C.variable_censored e w q cyclic τ (C.onTape w dg) ok
  have F : C.freshVarying e w q cyclic (C.onTape w dg) =ᵈ
      Option.map (C.display e) <$> (real C cyclic M q >>= restore C e dg base L) := by
    change C.boundPlay e w q dg cyclic =ᵈ _
    rw [C.boundPlay_law e w q dg cyclic ok]
    exact (coreOnly C e w q dg cyclic base ok gen).map _
  have G := F.map (censor hit ∘ completeView τ)
  rw [Functor.map_map,map_bind] at G
  exact E.trans G

theorem subsample {A : Type} (bad : A → Prop) [DecidablePred bad] (X : ProbComp A) :
    part id (censor bad <$> X) X := by
  intro t
  rw [prEvent_map]
  apply prEvent_mono
  rintro z ⟨y,h,hy⟩
  by_cases b : bad z
  · simp [censor,b] at h
  · simp [censor,b] at h
    exact h.symm ▸ hy

/-- Two honest holders pay at most one hit charge. A pre-existing
genuine abort remains a non-hit observation of its own. -/
theorem oneHit (ok : C.Valid e w) (good : C.Valid e u)
    (gen : Function.Surjective fun a : BLSScalar => a • base)
    (same : C.publish w q = C.publish u q)
    (prior : Finset (PSDatePm.Address GT 6 2 1))
    (cover : ∀ d, C.Covers τ q d prior) (ε : ℝ≥0∞)
    (front : tv (real C cyclic M q) (real C cyclic (C.toConfig.fullVector u) q) ≤ ε) :
    tv (C.boundRead e w q dg cyclic τ) (C.boundRead e u q dg cyclic τ)
      ≤ (prior.card : ℝ≥0∞) / blsOrder + ε := by
  rw [add_comm]
  refine unmask id _ _ _ _ _ _ ?_ (subsample hit _) (subsample hit _) ?_
  · let : MeasurableSpace (Option Trial) := ⊤
    rw [tv,measureETVDist_congr (marked C e w q dg cyclic base τ ok gen)
      (marked C e u q dg cyclic base τ good gen),same]
    exact (postprocess _ _ _).trans front
  · rw [prEvent_map]
    refine le_trans (b := Pr{let z ← C.boundRead e w q dg cyclic τ}[hit z]) ?_ ?_
    · apply prEvent_mono
      intro z h
      by_contra hb
      simp [censor,hb] at h
    · exact (C.variable_probability e w q cyclic τ (C.onTape w dg) ok).trans_le
        (C.variable_touched e w q cyclic (C.onTape w dg) τ ok.count cover)

end DeviceBinding.TripleProfile.Swap

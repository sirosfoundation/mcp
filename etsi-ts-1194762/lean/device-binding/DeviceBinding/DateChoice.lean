-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateBbsObserved
import DeviceBinding.DatePsObserved
import DeviceBinding.DateProfileFields

/-! # Public choice of credential in a single typed DATE experiment

The branch, installation, disclosed value and starting table are public.
The BBS issuer-linked sample is an input to the simulator alone.
On the PS branch the issuer is sampled by the client and the public
key remains in the view. No comparison hides which scheme was chosen.
A prior-address allowance is fixed before sampling the blindings.
-/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

inductive Start (GT : Type) where
  | bbs (σ : BTable)
  | ps (τ : PTable GT)

abbrev Label (GT : Type) := BLSScalar × Sum (BSetup × BTable) (PSetup × PTable GT)
abbrev Response (GT : Type) := Sum (Option BReport) (PVisible GT)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq GT] [DecidableEq (PSDate.Address GT 6 2 1)]
    (draw : ProbComp Nonce)
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

noncomputable def label (p : Parameters) (shown : BLSScalar) : Start GT → Label GT
  | .bbs σ => (shown,.inl (bPublic p shown,σ))
  | .ps τ => (shown,.inr (pPublic p,τ))

noncomputable def present (p : Parameters) (M : Record) : Start GT → ProbComp (Response GT)
  | .bbs σ => Sum.inl <$> bView p M draw e σ
  | .ps τ => Sum.inr <$> pView p M draw e base τ

noncomputable def simulate (aux : IssuerSample BlsG1) (pub : Label GT) :
    ProbComp (Response GT) :=
  match pub.2 with
  | .inl (setup,σ) => Sum.inl <$> bSim draw e σ aux setup
  | .inr (setup,τ) => Sum.inr <$> pSim draw e base τ setup pub.1

def Covered (p : Parameters) (M : Record) (aux : IssuerSample BlsG1)
    (start : Start GT) (m : ℕ) : Prop :=
  match start with
  | .bbs σ => Bm p.gen p.domain M ≠ 0 ∧ aux.Valid p.x ∧
      ∃ old, BCover p M σ old ∧ old.card ≤ m
  | .ps τ => ∃ old, PCover p τ old ∧ old.card ≤ m

variable (gen : Function.Surjective fun r : BLSScalar => r • base.val)
include gen

theorem single (p : Parameters) (M : Record) (aux : IssuerSample BlsG1)
    (start : Start GT) (m : ℕ) (ready : (DatePm.Ordered.ps p).Ready M)
    (cover : Covered p M aux start m) :
    Session.tv (present draw e base p M start)
      (simulate draw e base aux (label p (M 0) start)) ≤
      (m : ℝ≥0∞) / blsOrder := by
  cases start with
  | bbs σ =>
    obtain ⟨num,valid,old,h,sz⟩ := cover
    exact (keep_cost _ _ Sum.inl).trans
      ((bPrivate p M draw e σ aux ready num valid old h).trans
        (ENNReal.div_le_div_right (by exact_mod_cast sz) _))
  | ps τ =>
    obtain ⟨old,h,sz⟩ := cover
    exact (keep_cost _ _ Sum.inr).trans
      ((pPrivate p M draw e base τ ready gen old h).trans
        (ENNReal.div_le_div_right (by exact_mod_cast sz) _))

/-- The prior cache, displayed setup and choice are drawn jointly,
before signing and the fresh presentation. No uniformity of the
choice, registration or nonce law is needed for this TV bound. -/
theorem sampled {Z : Type} (setup : ProbComp Z) (p : Z → Parameters)
    (M : Z → Record) (start : Z → Start GT) (aux : Z → IssuerSample BlsG1)
    (m : Z → ℕ) (ok : ∀ z ∈ support setup, (DatePm.Ordered.ps (p z)).Ready (M z) ∧
      Covered (p z) (M z) (aux z) (start z) (m z)) :
    let pub := fun z => label (p z) (M z 0) (start z)
    Session.tv (setup >>= fun z => Prod.mk (pub z) <$> present draw e base (p z) (M z) (start z))
      (setup >>= fun z => Prod.mk (pub z) <$> simulate draw e base (aux z) (pub z)) ≤
      Session.average setup (fun z => (m z : ℝ≥0∞) / blsOrder) := by
  intro pub
  refine public_cost setup pub _ _ _ fun z hz => ?_
  exact single draw e base gen (p z) (M z) (aux z) (start z) (m z) (ok z hz).1 (ok z hz).2

def emptyStart (GT : Type) (bbs : Bool) : Start GT :=
  if bbs then .bbs (fun _ => none) else .ps (fun _ => none)

theorem fresh (p : Parameters) (M : Record) (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) (aux : IssuerSample BlsG1) (valid : aux.Valid p.x)
    (bbs : Bool) :
    present draw e base p M (emptyStart GT bbs) =ᵈ
      simulate draw e base aux (label p (M 0) (emptyStart GT bbs)) := by
  have cover : Covered p M aux (emptyStart GT bbs) 0 := by
    cases bbs
    · exact ⟨∅,(fun _ _ _ _ _ h => nomatch h),le_rfl⟩
    · exact ⟨num,valid,∅,(fun _ _ _ _ h => nomatch h),le_rfl⟩
  have bound := single draw e base gen p M aux _ _ ready cover
  simp only [Nat.cast_zero,ENNReal.zero_div] at bound
  exact Session.eq_of_zero bound

/-- On the real-to-real path no auxiliary pair is an input. -/
theorem compare (p : Parameters) (M V : Record)
    (rm : (DatePm.Ordered.ps p).Ready M) (rv : (DatePm.Ordered.ps p).Ready V)
    (nm : Bm p.gen p.domain M ≠ 0) (nv : Bm p.gen p.domain V ≠ 0)
    (disclosure : M 0 = V 0) (bbs : Bool) :
    present draw e base p M (emptyStart GT bbs) =ᵈ
      present draw e base p V (emptyStart GT bbs) := by
  let aux : IssuerSample BlsG1 := ⟨⟨Bm p.gen p.domain M,nm⟩,p.x • Bm p.gen p.domain M⟩
  have eq := fresh draw e base gen p M rm nm aux rfl bbs
  rw [disclosure] at eq
  exact eq.trans (fresh draw e base gen p V rv nv aux rfl bbs).symm

end DeviceBinding.DateComparison.Six

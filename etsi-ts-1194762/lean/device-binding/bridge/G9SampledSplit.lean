-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledProjection

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace Sampled

variable {limbs n L : ℕ} {State : Type}

variable (base : BbsEphRequest limbs n L) (pol : RegisteredIssuerPolicy L)

def other (sg : SigGens BlsG1 L) (pg : PedGens BlsG1) (pol : RegisteredIssuerPolicy L)
    (v : Candidates L) : Prop :=
  IsGenRel (allGens sg pg) v.generators ∨
  (v.collision.1 ≠ v.collision.2 ∧ pol.encode v.collision.1 = pol.encode v.collision.2) ∨
  IsGenRel [pg.Y0,pg.Y1] v.dateRel ∨ IsGenRel [tomGT,tomHT] v.deviceRel

/-- All four fixed-parameter games take the candidate from a single
unfiltered physical search. DATE and device are the two plugin terms. -/
def otherLoss (sg : SigGens BlsG1 L) (pg : PedGens BlsG1) (pol : RegisteredIssuerPolicy L)
    (P0 : ProbComp (Candidates L)) : ℝ≥0∞ :=
  adv (relExp (allGens sg pg) (Candidates.generators <$> P0)) +
  (adv (collExp pol.encode (Candidates.collision <$> P0)) +
  (adv (relExp [pg.Y0,pg.Y1] (Candidates.dateRel <$> P0)) +
   adv (relExp [tomGT,tomHT] (Candidates.deviceRel <$> P0))))

theorem other_games (sg : SigGens BlsG1 L) (pg : PedGens BlsG1) (pol : RegisteredIssuerPolicy L)
    (P0 : ProbComp (Candidates L)) :
    Pr{let v ← P0}[other sg pg pol v] ≤ otherLoss sg pg pol P0 := by
  let rel := fun v : Candidates L => IsGenRel (allGens sg pg) v.generators
  let col := fun v : Candidates L => v.collision.1 ≠ v.collision.2 ∧
    pol.encode v.collision.1 = pol.encode v.collision.2
  let rg := fun v : Candidates L => IsGenRel [pg.Y0,pg.Y1] v.dateRel
  let dv := fun v : Candidates L => IsGenRel [tomGT,tomHT] v.deviceRel
  simp only [otherLoss,adv,relExp,collExp,bind_pure_comp,prEvent_map,decide_eq_true_eq]
  exact (prEvent_or_le P0 rel (fun z => col z ∨ rg z ∨ dv z)).trans
    (add_le_add le_rfl ((prEvent_or_le P0 col (fun z => rg z ∨ dv z)).trans
      (add_le_add le_rfl (prEvent_or_le P0 rg dv))))

/-- Pay the statistical charge only on failures of clean recovery.
The issuer reductions need only dominate their part on clean paths. -/
theorem split_loss {Y : Type} (P0 : ProbComp Y)
    (sk : BLSScalar) (record : Y → Record L State)
    (out : Y → Candidates L) (ok returned clean valid : Y → Prop)
    (projected : Y → Guess L) (loss : ℝ≥0∞) (test : ProbComp Bool)
    (priced : Pr{let z ← P0}[ok z ∧ ¬ (returned z ∧ clean z)] ≤ loss)
    (split : ∀ z, returned z → valid z ∨ Candidates.Wins base.generators base.pedersen pol sk
      (record z).domain ((record z).signed.map Prod.fst) (out z))
    (same : ∀ z, projected z = ((out z).forge,(out z).secret))
    (paid : Pr{let z ← P0}[clean z ∧ issuerWin base pol sk (record z) (projected z)] ≤
      Pr{let b ← test}[b = true]) :
    Pr{let z ← P0}[ok z ∧ ¬ valid z] ≤
      Pr{let z ← out <$> P0}[other base.generators base.pedersen pol z] + loss +
      Pr{let b ← test}[b = true] := by
  rw [prEvent_map]
  let d := fun z => other base.generators base.pedersen pol (out z)
  let a := fun z => ok z ∧ ¬ (returned z ∧ clean z)
  let u := fun z => clean z ∧ issuerWin base pol sk (record z) (projected z)
  refine (prEvent_mono_of_support _ _ _ ?_).trans ((prEvent_or_le P0 (fun z => d z ∨ a z) u).trans
    (add_le_add ((prEvent_or_le P0 d a).trans (add_le_add le_rfl priced)) paid))
  intro z _ fail
  by_cases r : returned z ∧ clean z
  · rcases (split z r.1).resolve_left fail.2 with sig | secret | rest
    · right
      unfold u
      rw [same]
      exact ⟨r.2,.inl sig⟩
    · right
      unfold u
      rw [same]
      exact ⟨r.2,.inr secret⟩
    · exact .inl (.inl rest)
  · exact .inl (.inr ⟨fail.1,r⟩)

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint

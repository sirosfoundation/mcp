-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9HeavyAverage
import DeviceBinding.G9DeviceAliasTrials

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

open SharedShaXmd SharedShaReplay SharedShaReplay.FourEntry SharedShaReplay.ShakeFork
open SharedShaReplay.FourEntry.PublicFour SharedShaReplay.FourEntry.PublicFour.FieldCells

/-- SHAKE is independent of the outside SHA. Condition only on all
SHAKE prefixes, never on a selected presentation or success. -/
theorem per_prefix {T U Z : Type} [SampleableType T] [SampleableType U]
    (E : T × U → ProbComp Z) (event : T × U → Z → Prop) {loss : ℝ≥0∞}
    (h : ∀ u : U, Pr{let p ← (do let t ← $ᵗ T
                                 let z ← E (t,u)
                                 pure (t,z))}[event (p.1,u) p.2] ≤ loss) :
    Pr{let p ← after (X := fun _ => Z) E}[event p.1 p.2] ≤ loss := by
  let draw := fun p : T × U => Sigma.mk (β := fun _ => Z) p <$> E p
  have swap := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ T : ProbComp _) ($ᵗ U) (fun t u => draw (t,u))
  have law := swap.prEvent_eq (fun p => event p.1 p.2)
  change Pr{let p ← ($ᵗ (T × U)) >>= draw}[event p.1 p.2] ≤ loss
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  refine law.le.trans ?_
  apply prEvent_bind_le_of_forall_le
  intro u
  simpa only [draw, prEvent_norm] using h u

open SharedShaReplay.AuxiliaryXmd SharedShaReplay.AuxiliaryTransfer SharedShaReplay.AuxiliaryCommon
def pivotLoss (q u : ℕ) : ℝ≥0∞ :=
  (((q+4 : ℕ) : ℝ≥0∞) * u) / Fintype.card BindingDigest

def trialLoss (q u : ℕ) : ℝ≥0∞ :=
  (Fintype.card BindingDigest : ℝ≥0∞) * scalarBirthday q / (u + 1 : ℕ)

def ordinaryLoss (cfg : DeviceConfig) (q : ℕ) :=
  pivotLoss q (max bbsFiberBound (limit cfg 528))

def physicalLoss (cfg : DeviceConfig) (q scalarCut aliasCut : ℕ) :=
  ordinaryLoss cfg q +
    (pivotLoss q (scalarCut + 1) + 3 * trialLoss q scalarCut) +
    (pivotLoss q (aliasCut + 1) + trialLoss q aliasCut) +
    1 / 2^256

variable {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
  (msg : A → Fin 3 → ByteArray) (dev : DigestWords → A → DeviceFrame)
  (P : DigestWords → OracleComp RawSHA A)

/-- A finite cover chosen before the outside SHA. The full prefix table
can be used in choosing the raw SHA client. The cover has no cost term. -/
def recoveryKeys (cfg : DeviceConfig) : Finset ByteArray :=
  deviceKeys cfg ∪ Finset.univ.biUnion (fun u =>
    scalarTrialKeys msg (P u) C number ∪ deviceTrialKeys (dev u) (P u) C number)

variable (s : ∀ u H, Selection C H (dev u)) (score : A → Bool) (K : Finset ByteArray)

def attempt (e : Environment K) : ProbComp (Response n A) :=
  joint C number (extend K e.1) msg (dev e.2) (s e.2 _) (P e.2) score

local notation "Trial" => attempt C number msg dev P s score K

private theorem role_subset {ι : Type} [Fintype ι] (f : ι → Finset ByteArray)
    (u : ι) (keys : Finset ByteArray) : f u ⊆ keys ∪ Finset.univ.biUnion f := by
  intro x hx
  exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,hx⟩))

theorem priced (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (size : cfg.limbs * cfg.reps ≤ 65536) (entropy : 128 ≤ cfg.bits * cfg.reps)
    (covers : recoveryKeys C number msg dev P cfg ⊆ K)
    (registered : ∀ u a, Alias.Registered (dev u a).tail)
    (q : ℕ) (budget : ∀ u, IsQueryBoundP (P u) (fun _ => True) q)
    (fail : Environment K → Response n A → Prop)
    (point : ∀ e, Good K cfg fits 528 e →
      Pr{let z ← Trial e}[fail e z] ≤ ordinaryLoss cfg q +
        Pr{let z ← Trial e}[ScalarCollision C number (extend K e.1) msg z] +
        Pr{let z ← Trial e}[DeviceAlias C number (extend K e.1) (dev e.2) z])
    (scalarCut aliasCut : ℕ) :
    Pr{let p ← after (X := fun _ => Response n A) Trial}[fail p.1 p.2] ≤
      physicalLoss cfg q scalarCut aliasCut := by
  have roles (u : DigestWords) : scalarTrialKeys msg (P u) C number ∪
      deviceTrialKeys (dev u) (P u) C number ⊆ K := by
    exact Finset.Subset.trans (role_subset (fun w : DigestWords =>
      scalarTrialKeys msg (P w) C number ∪ deviceTrialKeys (dev w) (P w) C number) u (deviceKeys cfg)) covers
  have g := average_good (X := fun _ => Response n A) Trial (Good K cfg fits 528)
    (ordinaryLoss cfg q) (fun p => fail p.1 p.2)
    (fun p => ScalarCollision C number (extend K p.1.1) msg p.2)
    (fun p => DeviceAlias C number (extend K p.1.1) (dev p.1.2) p.2) point
  refine g.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_)
    (good_528 cfg fits size entropy K (Finset.Subset.trans Finset.subset_union_left covers)))
  · refine per_prefix Trial (fun e => ScalarCollision C number (extend K e.1) msg) ?_
    intro u
    exact scalarCollision_bound msg (P u) C number (budget u) K
      (Finset.Subset.trans Finset.subset_union_left (roles u)) (dev u)
      (fun t => s u (extend K t)) score scalarCut
  · refine per_prefix Trial (fun e => DeviceAlias C number (extend K e.1) (dev e.2)) ?_
    intro u
    exact deviceAlias_bound (dev u) (P u) C number (registered u) (budget u) K
      (Finset.Subset.trans Finset.subset_union_right (roles u)) msg
      (fun t => s u (extend K t)) score aliasCut

end
end DeviceBinding.Occupancy

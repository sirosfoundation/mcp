-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FieldRoles
import DeviceBinding.G9TransferOccupancy
import DeviceBinding.G9ShakeOccupancy

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

open SharedShaXmd SharedShaReplay SharedShaReplay.FourEntry SharedShaReplay.ShakeFork
open SharedShaReplay.FourEntry.PublicFour SharedShaReplay.FourEntry.PublicFour.FieldCells

/-- The order of the field proof does not depend on the PA profile.
The union counts all 128 possible PA rounds, even when some are unused. -/
def fieldWeight := (coordinatePrime + coordinatePrime) + (coordinatePrime + coordinatePrime) +
  128 * (coordinatePrime + coordinatePrime)

theorem fields_rare (k : ℕ) (p : Profile) (K : Finset ByteArray) (covers : allKeys ⊆ K) :
    Small k fieldWeight (fun t : ↥K → BindingDigest =>
      ¬ DeviceFieldFibres p (extend K t) (fieldLimit k)) := by
  let fail := fun i : SMRound => fun t : ↥K → BindingDigest =>
    ¬ DeviceFibres (deviceRoleValue (extend K t) (.pa i)) (fieldLimit k)
  have pa_all := small_union fail (fun i => role_rare_all k K covers (.pa i))
  rw [show Fintype.card SMRound = 128 from Fintype.card_fin _] at pa_all
  apply (((role_rare_all k K covers .onCurve).or (role_rare_all k K covers .link)).or pa_all).mono
  intro t bad
  by_contra good
  push Not at good
  exact bad ⟨good.1.1, good.1.2, fun _ i => not_not.mp (good.2 i)⟩

def deviceKeys (cfg : DeviceConfig) := allKeys ∪ transferKeys cfg

def weight (limbs : ℕ) := 2^128 + (limbs * 2^128 + fieldWeight)

abbrev Environment (K : Finset ByteArray) := (↥K → BindingDigest) × DigestWords

def Good (K : Finset ByteArray) (cfg : DeviceConfig) (fits : cfg.bits ≤ 256) (k : ℕ)
    (e : Environment K) : Prop :=
  DeviceFibres e.2 (rootLimit k) ∧
  (∀ j, DeviceFibres (transferPrefixes cfg fits (extend K e.1) j) (rootLimit k)) ∧
  DeviceFieldFibres cfg.profile (extend K e.1) (fieldLimit k)

/-- All direct and XMD challenges use the same SHA function, with a
separate uniform function for the SHAKE prefix. No fresh replies
are assigned to repeated inputs, even across different XMD roles. -/
theorem good_except (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (size : cfg.limbs * cfg.reps ≤ 65536) (entropy : 128 ≤ cfg.bits * cfg.reps)
    (K : Finset ByteArray) (covers : deviceKeys cfg ⊆ K) (k : ℕ) :
    Small k (weight cfg.limbs) (fun e => ¬ Good K cfg fits k e) := by
  have sm := (shake_rare k).lift_left (W := ↥K → BindingDigest)
  have tr := transfer_rare cfg fits size entropy K (Finset.Subset.trans Finset.subset_union_right covers) k
  have f := fields_rare k cfg.profile K (Finset.Subset.trans Finset.subset_union_left covers)
  apply (sm.or (tr.or f).lift_right).mono
  intro e fail
  by_contra good
  push Not at good
  exact fail ⟨good.1,good.2.1,good.2.2⟩

def limit (cfg : DeviceConfig) (k : ℕ) :=
  deviceCutoff cfg.profile cfg.limbs (rootLimit k) (rootLimit k) (fieldLimit k)

theorem Good.not_heavy {K : Finset ByteArray} {cfg : DeviceConfig} {fits : cfg.bits ≤ 256}
    {k : ℕ} {e : Environment K} (good : Good K cfg fits k e)
    {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (dev : A → DeviceFrame) (G : PublicShake) (z : Response n A) :
    ¬ Heavy C number (extend K e.1) dev {cfg with shake := joinedShake G e.2}
      (limit cfg k) z :=
  not_heavy_joined_of_fibres C number _ dev cfg fits G _ _ _ _ good.1 good.2.1 good.2.2 z

end
end DeviceBinding.Occupancy

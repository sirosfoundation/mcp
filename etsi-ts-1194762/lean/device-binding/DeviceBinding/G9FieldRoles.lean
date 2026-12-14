-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FieldOccupancy
import DeviceBinding.G9OccupancyProbability
import DeviceBinding.G9FieldTable
import DeviceBinding.G9DeviceHeavy

/-! Transfer the one-role occupancy estimate to the actual registered
field challenges. The full four-entry pivot preserves these cells
before and after selection of the physical frame. -/
namespace DeviceBinding.Occupancy
open OracleComp OracleSpec SharedShaReplay SharedShaReplay.FourEntry
open SharedShaReplay.FourEntry.PublicFour SharedShaReplay.FourEntry.PublicFour.FieldCells
open SharedShaReplay.ShakeFork
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

theorem role_value (H : PublicSHA) (r : FieldRole) (w : BindingDigest) :
    deviceRoleValue H r w = fieldChallenge (word (pull r H) w) := rfl

/-- A fibre violating the cutoff has a member. Its target therefore
lies in the coordinate field, even though deviceRoleValue is Nat-valued. -/
theorem role_crowded (k : ℕ) (H : PublicSHA) (r : FieldRole)
    (bad : ¬ DeviceFibres (deviceRoleValue H r) (fieldLimit k)) :
    fieldCrowded k (pull r H) := by
  unfold DeviceFibres at bad
  obtain ⟨y,hy⟩ := not_forall.mp bad
  have large := Nat.lt_of_not_ge hy
  obtain ⟨w,hit⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  have eq := (Finset.mem_filter.mp hit).2
  have fits : y < coordinatePrime := by
    rw [← eq,role_value,fieldChallenge]
    exact Nat.mod_lt _ (by decide)
  exact ⟨⟨y,fits⟩,large.le⟩

/-- Full four-entry replay and the later binding substitution both
preserve every role at every root, including PA rounds. -/
theorem role_kept {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (c : Words n) (x : DeviceFrame) (r : FieldRole) (d : BindingDigest) :
    deviceRoleValue (substitute (sha C number outside c) x.key d) r d =
      deviceRoleValue outside r d := by
  rw [role_value, pull_substitute, pull_sha, role_value]

theorem not_heavy_joined_of_fibres {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (outside : PublicSHA) (dev : A → DeviceFrame) (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (G : PublicShake) (words : DigestWords) (Bsm Bt Bf : ℕ) (sm : DeviceFibres words Bsm)
    (tr : ∀ j, DeviceFibres (transferPrefixes cfg fits outside j) Bt)
    (fields : DeviceFieldFibres cfg.profile outside Bf) (z : Response n A) :
    ¬ Heavy C number outside dev {cfg with shake := joinedShake G words}
      (deviceCutoff cfg.profile cfg.limbs Bsm Bt Bf) z :=
  not_heavy_joined C number outside dev cfg fits G words Bsm Bt Bf sm tr fields z
    (role_kept C number outside z.1.1 (dev z.1.2.1))

/-- Probability of the complete one-role test over all replacement
roots and all targets. The table is sampled before any choice of
retained output, and the two second-stage tables reuse collisions. -/
theorem role_rare (k : ℕ) (r : FieldRole) (K : Finset ByteArray) (covers : keys r ⊆ K) :
    Small k (coordinatePrime + coordinatePrime) (fun t : ↥K → BindingDigest =>
      ¬ DeviceFibres (deviceRoleValue (extend K t) r) (fieldLimit k)) := by
  have rare : Small k (coordinatePrime + coordinatePrime) (fun t : ↥K → BindingDigest =>
      fieldCrowded k (pull r (extend K t))) := by
    rw [small_pr_iff, uniform_event r K covers (fieldCrowded k)]
    exact (small_pr_iff _).mp (field_rare k)
  exact rare.mono fun t => role_crowded k (extend K t) r

/-- Each role in the common cover has the same marginal bound. This
also covers all PA rounds with their shared B1 and B2 addresses. -/
theorem role_rare_all (k : ℕ) (K : Finset ByteArray) (covers : allKeys ⊆ K) (r : FieldRole) :
    Small k (coordinatePrime + coordinatePrime) (fun t : ↥K → BindingDigest =>
      ¬ DeviceFibres (deviceRoleValue (extend K t) r) (fieldLimit k)) :=
  role_rare k r K (Finset.Subset.trans (keys_subset r) covers)

/-- Count actual on-curve repetitions of the selected centre. Both
the centre and the replay schedule can use the entire early table.
There is no union bound over possible retained frames. -/
theorem onCurve_retained_rare {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (k : ℕ) (K : Finset ByteArray) (covers : keys .onCurve ⊆ K)
    (dev : A → DeviceFrame) (cfg : DeviceConfig) (select : (↥K → BindingDigest) → Response n A) :
    Small k (coordinatePrime + coordinatePrime) (fun t : ↥K → BindingDigest =>
      let z := select t
      let H := sha C number (extend K t) z.1.1
      let x := dev z.1.2.1
      fieldLimit k < (Finset.univ.filter fun d =>
        fieldChallenge (reply cfg (substitute H x.key d) x.key).onCurve =
          fieldChallenge (reply cfg H x.key).onCurve).card) := by
  apply (role_rare k .onCurve K covers).mono
  intro t large fibres
  let z := select t
  let H := sha C number (extend K t) z.1.1
  let x := dev z.1.2.1
  have bound := fibres (fieldChallenge (reply cfg H x.key).onCurve)
  apply (Nat.not_lt_of_ge bound)
  change fieldLimit k < (Finset.univ.filter fun d =>
    fieldChallenge (reply cfg (substitute (sha C number (extend K t) z.1.1) x.key d) x.key).onCurve =
      fieldChallenge (reply cfg H x.key).onCurve).card at large
  refine lt_of_lt_of_le large (Finset.card_le_card ?_)
  intro d hd
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have same := (Finset.mem_filter.mp hd).2
  rw [onCurve,pull_sha] at same
  exact same

end
end DeviceBinding.Occupancy

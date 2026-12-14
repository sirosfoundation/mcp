-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import HonestFourBbsPhysical
import DeviceBinding.G9HeavyProbability
import DeviceBinding.FourWalletRetryBudget

namespace DeviceBinding.AcceptedTranscript.G2.BbsMarginal
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket ENNReal
open SharedShaReplay.FourEntry.PublicFour.FieldCells SharedShaReplay.AuxiliaryCommon Occupancy
open G1.FourWalletRetry
open scoped Classical
noncomputable section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 320000
set_option maxRecDepth 10000

def zeroSet : Finset BindingDigest := {0,⟨p256Order,by decide⟩}
theorem in_zeroSet (d : BindingDigest) (bad : deviceSignatureRepresentative d = 0) : d ∈ zeroSet := by
  have v := congrArg ZMod.val bad
  change ZMod.val (d.val : ZMod p256Order) = _ at v
  rw [ZMod.val_natCast,ZMod.val_zero] at v
  have dbl : d.val < 2 * p256Order := d.isLt.trans_le (by decide)
  have e : d.val = 0 ∨ d.val = p256Order := by
    by_cases lt : d.val < p256Order
    · exact Or.inl ((Nat.mod_eq_of_lt lt).symm.trans v)
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt lt),Nat.mod_eq_of_lt (by omega)] at v
      omega
  rw [zeroSet,Finset.mem_insert,Finset.mem_singleton]
  exact e.imp (fun a => Fin.ext a) (fun a => Fin.ext a)

abbrev SaltTable := DeviceSignatureSalt → BindingDigest

def high (f : SaltTable) : Prop := 2^254 ≤ hits (fun _ => zeroSet) f

private theorem abstract_rare {D W : Type} [Fintype D] [DecidableEq D] [Fintype W] [Nonempty W]
    (equal : Fintype.card D = Fintype.card W) (S : Finset W) (card : S.card ≤ 2)
    (k t : Nat) (size : 2*2+k ≤ t) :
    Occupancy.Small k 1 (fun f : D → W => t ≤ hits (fun _ => S) f) := by
  have bound : Occupancy.Small k 1 (fun f : D → W => 2 * 2 + k ≤ hits (fun _ => S) f) := by
    apply (Occupancy.small_iff _).mpr
    rw [Nat.one_mul]
    refine rare (D := D) (fun _ => S) k 2 (by decide) ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,equal]
    exact (Nat.mul_le_mul_left _ card).trans_eq (Nat.mul_comm _ _)
  exact bound.mono (fun _ bad => le_trans size bad)

theorem rare_salts : Occupancy.Small 2304 1 high :=
  abstract_rare (D := DeviceSignatureSalt) (W := BindingDigest) rfl zeroSet
    (by decide) 2304 (2^254) (by decide)

variable {L N U k : Nat} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k TomPoint cfg)
local notation "Count" => h.deviceContext.stmt.commitments.length
variable (K : Finset ByteArray)
local notation "W" => BbsWorldDraw Count cfg.reps K
local notation "Rho" => (Fin Count → TomScalar)

theorem message_law (cells : Count * cfg.reps ≤ 65536) (m : DeviceSignatureSalt → ByteArray)
    (inj : Function.Injective m) (covered : ∀ s, m s ∈ K) :
    (fun z : W => bbsPublicFunction z ∘ m) <$> ($ᵗ W) =ᵈ ($ᵗ SaltTable) := by
  let i := fun s => (⟨m s, covered s⟩ : ↥K)
  have h1 := (bbsPublicTable_uniform cells K).map (fun f => f ∘ i)
  rw [Functor.map_map] at h1
  exact h1.trans (uniform_restriction i (fun _ _ e => inj (congrArg Subtype.val e)) (Equiv.refl SaltTable))

variable (init : SharedShaXmd.Cache)
def msgAt (r : Rho) : DeviceSignatureSalt → ByteArray :=
  h.deviceContext.message (SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness r)


private theorem prior_size {A : Type} [Fintype A] (m : A → ByteArray) (inj : Function.Injective m)
    (prior : Finset ByteArray) :
    (Finset.univ.filter (fun s => m s ∈ prior)).card ≤ prior.card := by
  refine Finset.card_le_card_of_injOn m ?_ inj.injOn
  intro s hs
  exact (Finset.mem_filter.mp hs).2

private theorem separate {A : Type} [Fintype A] [DecidableEq A] (m : A → ByteArray)
    (inj : Function.Injective m) (prior : Finset ByteArray)
    (actual full : ByteArray → BindingDigest)
    (fresh : ∀ b, b ∉ prior → actual b = full b) :
    (Finset.univ.filter fun s => deviceSignatureRepresentative (actual (m s)) = 0).card ≤
    prior.card + hits (fun _ => zeroSet) (full ∘ m) := by
  let pre := Finset.univ.filter (fun s => m s ∈ prior)
  let _ : DecidableEq BindingDigest := fun a b => Classical.propDecidable (a = b)
  let hit := Finset.univ.filter (fun s => full (m s) ∈ zeroSet)
  have hitsBound : hit.card ≤ hits (fun _ => zeroSet) (full ∘ m) := by
    apply Finset.card_le_card
    intro x h
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)
  refine (Finset.card_le_card (t := pre ∪ hit) ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior_size m inj prior) hitsBound))
  intro s hs
  by_cases mem : m s ∈ prior
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩))
  · have bad := (Finset.mem_filter.mp hs).2
    rw [fresh _ mem] at bad
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, in_zeroSet _ bad⟩))

theorem mass_of_low (a : W) (m : DeviceSignatureSalt → ByteArray)
    (inj : Function.Injective m) (prior : Finset ByteArray) (limit : prior.card ≤ 2^254)
    (fresh : ∀ b, b ∉ prior → init b = none)
    (low : ¬ high (bbsPublicFunction a ∘ m)) :
    zeroRepresentativeMass m (extendSHA h K init a) ≤ 1 / 2 := by

  have small : hits (fun _ => zeroSet) (bbsPublicFunction a ∘ m) ≤ 2^254 := le_of_not_ge low
  have count := (separate m inj prior (extendSHA h K init a) (bbsPublicFunction a)
    (fun b hb => by rw [extendSHA,fresh _ hb]; rfl)).trans
    ((Nat.add_le_add limit small).trans (show 2^254+2^254 ≤ 2^255 by decide))
  rw [zeroRepresentativeMass, SampleableType.prEvent_uniformSample, Fintype.card_fin]
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr count) _).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

theorem salt_union (cells : Count * cfg.reps ≤ 65536)
    (inj : ∀ r, Function.Injective (msgAt h r))
    (cover : ∀ r s, msgAt h r s ∈ K) :
    Small 2304 (Fintype.card Rho * 1)
      (fun a : W => ∃ r, high (bbsPublicFunction a ∘ msgAt h r)) := by
  apply small_union (fun r a => high (bbsPublicFunction a ∘ msgAt h r))
  intro r
  apply (Occupancy.small_pr_iff _).mpr
  have e := (message_law h K cells _ (inj r) (cover r)).prEvent_eq high
  rw [prEvent_map] at e
  exact e.le.trans ((Occupancy.small_pr_iff _).mp rare_salts)

theorem reserve_salt (cnt : Count ≤ 8) :
    ((Fintype.card Rho * 1 : Nat) : ℝ≥0∞) / 2^2304 ≤ 1 / 2^256 := by
  have bound : Fintype.card Rho * 1 ≤ 2^2048 := by
    rw [Nat.mul_one,Fintype.card_fun,Fintype.card_fin]
    change Fintype.card (ZMod tomOrder) ^ Count ≤ _
    rw [ZMod.card]
    refine le_trans (Nat.pow_le_pow_left (by decide : tomOrder ≤ 2^256) _) ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cast : ((Fintype.card Rho * 1 : Nat) : ℝ≥0∞) ≤ 2^2048 := by exact_mod_cast bound
  refine (ENNReal.div_le_div_right cast _).trans ?_
  rw [ENNReal.div_le_iff (by positivity) (ENNReal.pow_ne_top (by norm_num)),
    div_eq_mul_inv, one_mul, mul_comm ((2 : ℝ≥0∞)^256)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (ENNReal.pow_ne_top (by norm_num))),
    ← pow_add]

theorem tail_rare (cells : Count * cfg.reps ≤ 65536) (cnt : Count ≤ 8)
    (cap : h.deviceContext.cap = 128)
    (prior : Finset ByteArray) (limit : prior.card ≤ 2^254)
    (fresh : ∀ b, b ∉ prior → init b = none)
    (inj : ∀ r, Function.Injective (msgAt h r))
    (cover : ∀ r s, msgAt h r s ∈ K) :
    Pr{let a ← ($ᵗ W)}[¬ TailOK h (extendSHA h K init a) signerTail] ≤ 1 / 2^256 := by
  refine le_trans ?_ (((Occupancy.small_pr_iff _).mp (salt_union h K cells inj cover)).trans (reserve_salt h cnt))
  apply prEvent_mono_of_support
  intro a _ bad
  by_contra! no
  apply bad
  intro r
  dsimp only
  rw [cap]
  exact signerTail_le (mass_of_low h K init a (msgAt h r) (inj r) prior limit fresh (no r))

end
end DeviceBinding.AcceptedTranscript.G2.BbsMarginal

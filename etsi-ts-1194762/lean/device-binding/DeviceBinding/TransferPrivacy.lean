-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ParsedVerifier
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! # A fixed-challenge simulator for one commitment-transfer entry

The sampled integer mask has the `z_bits` width of `TransferCommit`. The
public outcome is the successful announcement and response, or `none` on
abort. The simulator derives the announcement from the verifier equations.
-/

namespace DeviceBinding

open OracleComp OracleSpec ENNReal

private instance (cfg : TransferConfig) : NeZero cfg.upper := ⟨pow_ne_zero _ (by decide)⟩

private theorem TransferConfig.lower_le_upper (cfg : TransferConfig) : cfg.lower ≤ cfg.upper :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)

/-- The mask spaces sampled by `TransferCommit`. -/
abbrev TransferMasks (cfg : TransferConfig) := Fin cfg.upper × BLSScalar × TomScalar

/-- One successful entry retains both exact verifier announcements and its response. -/
abbrev TransferLocalTranscript (G1 Tom : Type) := (TransferStatement G1 Tom) × TransferPayload

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

/-- One real fixed-challenge entry, with its private integer and openings. -/
noncomputable def transferLocalReal (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (D : G1) (T : Tom) (m : Nat) (s : BLSScalar) (rho : TomScalar) (c : Nat) :
    ProbComp (Option (TransferLocalTranscript G1 Tom)) :=
  (fun mask : TransferMasks cfg =>
    let (kappa, k1, k2) := mask
    let z := kappa.val + c * m
    if cfg.lower ≤ z ∧ z < cfg.upper then
      some (⟨D, T, (kappa.val : BLSScalar) • Y0 + k1 • Y1,
        (kappa.val : TomScalar) • GT + k2 • HT⟩,
        ⟨z, k1 + (c : BLSScalar) * s, k2 + (c : TomScalar) * rho⟩)
    else none) <$> ($ᵗ TransferMasks cfg)

private noncomputable def transferLocalPublic (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (D : G1) (T : Tom) (c : Nat) (mask : TransferMasks cfg) : Option (TransferLocalTranscript G1 Tom) :=
  let (z, s1, s2) := mask
  if cfg.lower ≤ z.val then
    some (⟨D, T, (z.val : BLSScalar) • Y0 + s1 • Y1 - (c : BLSScalar) • D,
      (z.val : TomScalar) • GT + s2 • HT - (c : TomScalar) • T⟩, ⟨z.val, s1, s2⟩)
  else none

/-- One simulated entry requires the public commitments and the fixed challenge. -/
noncomputable def transferLocalSim (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (D : G1) (T : Tom) (c : Nat) : ProbComp (Option (TransferLocalTranscript G1 Tom)) :=
  transferLocalPublic cfg Y0 Y1 GT HT D T c <$> ($ᵗ TransferMasks cfg)

private theorem transferLocal_announcement {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (Y0 Y1 : G) (k c m : Nat) (r s : F) :
    ((k + c * m : Nat) : F) • Y0 + (r + (c : F) * s) • Y1 -
      (c : F) • ((m : F) • Y0 + s • Y1) = (k : F) • Y0 + r • Y1 := by
  simp only [Nat.cast_add, Nat.cast_mul, smul_add, add_smul, mul_smul]
  abel

/-- Accepted transcripts and the abort symbol have exactly the public simulator's
law for every witness opening the two commitments and every in-range challenge. -/
theorem transferLocalReal_sim {cfg : TransferConfig} (Y0 Y1 : G1) (GT HT : Tom)
    (D : G1) (T : Tom) {m c : Nat} (s : BLSScalar) (rho : TomScalar)
    (hm : m < 2 ^ cfg.bx) (hc : c < cfg.challengeBound)
    (hD : D = (m : BLSScalar) • Y0 + s • Y1) (hT : T = (m : TomScalar) • GT + rho • HT) :
    transferLocalReal cfg Y0 Y1 GT HT D T m s rho c =ᵈ transferLocalSim cfg Y0 Y1 GT HT D T c := by
  classical
  let shift : TransferMasks cfg ≃ TransferMasks cfg := Equiv.prodCongr
    (Equiv.addRight (Fin.ofNat cfg.upper (c * m)))
    (Equiv.prodCongr (Equiv.addRight ((c : BLSScalar) * s)) (Equiv.addRight ((c : TomScalar) * rho)))
  have hshift : c * m < cfg.lower := by
    simpa only [TransferConfig.lower, TransferConfig.challengeBound, pow_add, mul_comm] using
      Nat.mul_lt_mul_of_lt_of_lt hc hm
  have hshiftUpper := hshift.trans_le cfg.lower_le_upper
  unfold transferLocalReal transferLocalSim
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective shift.bijective).map
    (transferLocalPublic cfg Y0 Y1 GT HT D T c)
  rw [Functor.map_map] at h
  convert h using 2
  funext mask
  rcases mask with ⟨k, r, t⟩
  have hk := k.isLt
  have hz : ((shift (k, r, t)).1 : Nat) = (k.val + c * m) % cfg.upper := by
    change ((k + (Fin.ofNat cfg.upper (c * m)) : Fin cfg.upper) : Nat) = _
    rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hshiftUpper]
  change _ = (if cfg.lower ≤ ((shift (k, r, t)).1 : Nat) then _ else none)
  by_cases hu : k.val + c * m < cfg.upper
  · rw [hz, Nat.mod_eq_of_lt hu]
    by_cases hl : cfg.lower ≤ k.val + c * m
    · have hresp : ((shift (k, r, t)).1 : Nat) = k.val + c * m := hz.trans (Nat.mod_eq_of_lt hu)
      have hs1 : (shift (k, r, t)).2.1 = r + (c : BLSScalar) * s := rfl
      have hs2 : (shift (k, r, t)).2.2 = t + (c : TomScalar) * rho := rfl
      simp only [hl, hu, and_self, ite_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · congr 1
        · change _ = (((shift (k, r, t)).1.val : BLSScalar) • Y0 + (shift (k, r, t)).2.1 • Y1 -
            (c : BLSScalar) • D)
          rw [hresp, hs1, hD]
          exact (transferLocal_announcement Y0 Y1 k.val c m r s).symm
        · change _ = (((shift (k, r, t)).1.val : TomScalar) • GT + (shift (k, r, t)).2.2 • HT -
            (c : TomScalar) • T)
          rw [hresp, hs2, hT]
          exact (transferLocal_announcement GT HT k.val c m t rho).symm
      · change TransferPayload.mk (k.val + c * m) _ _ =
          TransferPayload.mk (shift (k, r, t)).1.val (shift (k, r, t)).2.1 (shift (k, r, t)).2.2
        rw [hresp, hs1, hs2]
    · simp [hl]
  · have hwrap : k.val + c * m - cfg.upper < cfg.lower := by omega
    have hmod := (Nat.mod_eq_sub_mod (Nat.le_of_not_gt hu)).trans
      (Nat.mod_eq_of_lt (hwrap.trans_le cfg.lower_le_upper))
    rw [hz, hmod]
    simp [hu, Nat.not_le.mpr hwrap]

/-- A simulated successful entry is accepted by the exact typed transfer checks. -/
theorem transferLocalSim_verify {cfg : TransferConfig} {Y0 Y1 : G1} {GT HT : Tom}
    {D : G1} {T : Tom} {c : Nat} (hc : c < cfg.challengeBound)
    {out : TransferLocalTranscript G1 Tom}
    (hout : some out ∈ support (transferLocalSim cfg Y0 Y1 GT HT D T c)) :
    out.1.D = D ∧ out.1.T = T ∧ TransferVerify cfg Y0 Y1 GT HT out.1 (out.2.response c) := by
  rw [transferLocalSim, support_map] at hout
  obtain ⟨⟨z, s1, s2⟩, _, he⟩ := hout
  change (if cfg.lower ≤ z.val then _ else none) = some out at he
  split at he
  · rename_i hlow
    obtain rfl := Option.some.inj he
    exact ⟨rfl, rfl, ⟨hlow, z.isLt, hc, (sub_add_cancel ..).symm, (sub_add_cancel ..).symm⟩⟩
  · cases he

/-- The probability of a transfer abort at a fixed in-range challenge is the
same for all openings. The ratio is `2^(bx+bc) / 2^(bx+bc+bf)`. -/
theorem transferLocalSim_abort (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (D : G1) (T : Tom) (c : Nat) :
    Pr{let x ← transferLocalSim cfg Y0 Y1 GT HT D T c}[x = none] =
      (cfg.lower : ℝ≥0∞) / cfg.upper := by
  classical
  rw [transferLocalSim, prEvent_map]
  rw [prEvent_congr _ _ (fun mask : TransferMasks cfg => mask.1.val < cfg.lower) ?_]
  · rw [SampleableType.prEvent_uniformSample_fst (β := BLSScalar × TomScalar)
      (fun k : Fin cfg.upper => k.val < cfg.lower), SampleableType.prEvent_uniformSample, Fintype.card_fin]
    let small : Finset (Fin cfg.upper) := Finset.univ.filter fun k => k.val < cfg.lower
    let equiv : ↥small ≃ Fin cfg.lower :=
      ⟨fun k => ⟨k.val.val, (Finset.mem_filter.mp k.property).2⟩,
       fun k => ⟨⟨k.val, k.isLt.trans_le cfg.lower_le_upper⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩,
       fun _ => rfl, fun _ => rfl⟩
    have he := Fintype.card_congr equiv
    rw [Fintype.card_coe, Fintype.card_fin] at he
    rw [show (Finset.univ.filter (fun k : Fin cfg.upper => k.val < cfg.lower)).card = cfg.lower from he]
  · rintro ⟨k, r, t⟩
    by_cases h : cfg.lower ≤ k.val
    · simp [transferLocalPublic, h, Nat.not_lt.mpr h]
    · simp [transferLocalPublic, h, Nat.lt_of_not_ge h]

end DeviceBinding

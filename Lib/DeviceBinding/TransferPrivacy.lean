-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ParsedVerifier
import Mathlib.Logic.Equiv.Fin.Basic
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

/-- A transfer entry as seen by a checker of set selection. Both announcements
remain in the output when the responder aborts. -/
abbrev ObservedTransferEntry (G1 Tom : Type) := (G1 × Tom) × Option TransferPayload

private def observedRealAt (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (m : Nat) (s : BLSScalar) (rho : TomScalar) (c : Nat) (mask : TransferMasks cfg) :
    ObservedTransferEntry G1 Tom :=
  let (kappa, k1, k2) := mask
  let z := kappa.val + c * m
  (( (kappa.val : BLSScalar) • Y0 + k1 • Y1, (kappa.val : TomScalar) • GT + k2 • HT),
    if cfg.lower ≤ z ∧ z < cfg.upper then
      some ⟨z, k1 + (c : BLSScalar) * s, k2 + (c : TomScalar) * rho⟩
    else none)

/-- The real fixed-challenge entry, retaining its first messages on every branch. -/
noncomputable def transferObservedReal (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (m : Nat) (s : BLSScalar) (rho : TomScalar) (c : Nat) : ProbComp (ObservedTransferEntry G1 Tom) :=
  observedRealAt cfg Y0 Y1 GT HT m s rho c <$> ($ᵗ TransferMasks cfg)

private def observedSimAt (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (D : G1) (T : Tom) (c : Nat) (mask : TransferMasks cfg) : ObservedTransferEntry G1 Tom :=
  let (z, s1, s2) := mask
  if cfg.lower ≤ z.val then
    (((z.val : BLSScalar) • Y0 + s1 • Y1 - (c : BLSScalar) • D,
      (z.val : TomScalar) • GT + s2 • HT - (c : TomScalar) • T), some ⟨z.val, s1, s2⟩)
  else ((s1 • Y1, s2 • HT), none)

/-- Draw uniformly blinded announcements on abort. On success, recover the
announcements from the public commitments, challenge and sampled responses. -/
noncomputable def transferObservedSim (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (D : G1) (T : Tom) (c : Nat) : ProbComp (ObservedTransferEntry G1 Tom) :=
  observedSimAt cfg Y0 Y1 GT HT D T c <$> ($ᵗ TransferMasks cfg)

/-- Exact fixed-challenge laws for the first messages and the complete outcome
of the transfer entry. The generator relations are used to translate coins
on the abort branch and do not enter the simulator. -/
theorem transferObservedReal_sim {cfg : TransferConfig} (Y0 Y1 : G1) (GT HT : Tom) (D : G1) (T : Tom)
    {m c : Nat} (s : BLSScalar) (rho : TomScalar)
    (hm : m < 2 ^ cfg.bx) (hc : c < cfg.challengeBound)
    (hD : D = (m : BLSScalar) • Y0 + s • Y1) (hT : T = (m : TomScalar) • GT + rho • HT)
    (hY : ∃ f : BLSScalar, Y0 = f • Y1) (hG : ∃ f : TomScalar, GT = f • HT) :
    transferObservedReal cfg Y0 Y1 GT HT m s rho c =ᵈ transferObservedSim cfg Y0 Y1 GT HT D T c := by
  obtain ⟨g1, hg1⟩ := hY
  obtain ⟨g2, hg2⟩ := hG
  let moveInteger : Equiv.Perm (Fin cfg.upper) := Equiv.addRight (Fin.ofNat cfg.upper (c * m))
  let moveScalars (k : Fin cfg.upper) : Equiv.Perm (BLSScalar × TomScalar) :=
    if cfg.lower ≤ (moveInteger k).val then
      Equiv.prodCongr (Equiv.addRight ((c : BLSScalar) * s)) (Equiv.addRight ((c : TomScalar) * rho))
    else Equiv.prodCongr (Equiv.addRight ((k.val : BLSScalar) * g1)) (Equiv.addRight ((k.val : TomScalar) * g2))
  let shift : Equiv.Perm (TransferMasks cfg) :=
    ⟨fun (k, r) => (moveInteger k, moveScalars k r),
     fun (z, t) => (moveInteger.symm z, (moveScalars (moveInteger.symm z)).symm t),
     by rintro ⟨k, r⟩; simp, by rintro ⟨z, t⟩; simp⟩
  have hshift : c * m < cfg.lower := by
    simpa only [TransferConfig.lower, TransferConfig.challengeBound, pow_add, mul_comm] using
      Nat.mul_lt_mul_of_lt_of_lt hc hm
  have hshiftUpper := hshift.trans_le cfg.lower_le_upper
  unfold transferObservedReal transferObservedSim
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective shift.bijective).map
    (observedSimAt cfg Y0 Y1 GT HT D T c)
  rw [Functor.map_map] at h
  convert h using 2
  funext mask
  rcases mask with ⟨k, r, t⟩
  let z := moveInteger k
  have hz : z.val = (k.val + c * m) % cfg.upper := by
    change ((k + Fin.ofNat cfg.upper (c * m) : Fin cfg.upper) : Nat) = _
    rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hshiftUpper]
  have hband : cfg.lower ≤ k.val + c * m ∧ k.val + c * m < cfg.upper ↔ cfg.lower ≤ z.val := by
    have hk := k.isLt
    by_cases hu : k.val + c * m < cfg.upper
    · simp [hu, hz, Nat.mod_eq_of_lt hu]
    · have hwrap : k.val + c * m - cfg.upper < cfg.lower := by omega
      have hmod := (Nat.mod_eq_sub_mod (Nat.le_of_not_gt hu)).trans
        (Nat.mod_eq_of_lt (hwrap.trans_le cfg.lower_le_upper))
      simp [hu, hz, hmod, Nat.not_le.mpr hwrap]
  change observedRealAt cfg Y0 Y1 GT HT m s rho c (k, r, t) =
    observedSimAt cfg Y0 Y1 GT HT D T c (z, moveScalars k (r, t))
  by_cases hb : cfg.lower ≤ z.val
  · have hreal := hband.mpr hb
    have hval := hz.trans (Nat.mod_eq_of_lt hreal.2)
    have hp : moveScalars k (r, t) = (r + (c : BLSScalar) * s, t + (c : TomScalar) * rho) := by
      change cfg.lower ≤ (moveInteger k).val at hb
      simp only [moveScalars, ite_eq_left hb]
      rfl
    simp only [hp, observedRealAt, observedSimAt, ite_eq_left hreal, hval, ite_eq_left hreal.1,
      Prod.mk.injEq, and_true]
    exact ⟨by rw [hD]; exact (transferLocal_announcement Y0 Y1 k.val c m r s).symm,
      by rw [hT]; exact (transferLocal_announcement GT HT k.val c m t rho).symm⟩
  · have hreal : ¬ (cfg.lower ≤ k.val + c * m ∧ k.val + c * m < cfg.upper) := fun h => hb (hband.mp h)
    have hp : moveScalars k (r, t) = (r + (k.val : BLSScalar) * g1, t + (k.val : TomScalar) * g2) := by
      change ¬ cfg.lower ≤ (moveInteger k).val at hb
      simp only [moveScalars, ite_eq_right hb]
      rfl
    simp only [hp, observedRealAt, observedSimAt, ite_eq_right hb, ite_eq_right hreal, Prod.mk.injEq, and_true,
      hg1, hg2, mul_smul, add_smul]
    exact ⟨add_comm .., add_comm ..⟩

/-- The order in which transfer sets were reached, their first announcements,
and the complete response vector of the first successful set, if any. -/
structure TransferSelectionView (G1 Tom : Type) where
  entered : List (List (G1 × Tom))
  selected : Option (List TransferPayload)

/-- Select the first transfer set with no abort. A failed set contributes every
first message but no response to the selection view. The challenge vectors
are given at this experiment's boundary. -/
noncomputable def transferSetSelect {entries bound : Nat}
    (entry : Fin entries → Fin bound → ProbComp (ObservedTransferEntry G1 Tom)) :
    List (Fin entries → Fin bound) → ProbComp (TransferSelectionView G1 Tom)
  | [] => pure ⟨[], none⟩
  | c :: tail => do
    let current ← (List.finRange entries).mapM fun j => entry j (c j)
    let first := current.map Prod.fst
    match current.mapM Prod.snd with
    | some replies => pure ⟨[first], some replies⟩
    | none =>
      let r ← transferSetSelect entry tail
      pure ⟨first :: r.entered, r.selected⟩

private theorem listMapM_eq {A B : Type} {f g : A → ProbComp B}
    (eq : ∀ a, f a =ᵈ g a) (l : List A) : l.mapM f =ᵈ l.mapM g := by
  induction l with
  | nil => exact EvalDistEq.rfl
  | cons a rest ih =>
    simp only [List.mapM_cons]
    exact (eq a).bind fun _ => ih.bind fun _ => EvalDistEq.rfl

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem transferSetSelect_eq {entries bound : Nat}
    (real ideal : Fin entries → Fin bound → ProbComp (ObservedTransferEntry G1 Tom))
    (eq : ∀ j c, real j c =ᵈ ideal j c) (challenges : List (Fin entries → Fin bound)) :
    transferSetSelect real challenges =ᵈ transferSetSelect ideal challenges := by
  induction challenges with
  | nil => exact EvalDistEq.rfl
  | cons c tail ih =>
    unfold transferSetSelect
    refine (listMapM_eq (fun j => eq j (c j)) _).bind fun current => ?_
    cases current.mapM Prod.snd with
    | none => exact ih.bind fun _ => EvalDistEq.rfl
    | some replies => exact EvalDistEq.rfl

/-- Exact joint law of all entered first messages and the first released
response vector, for any fixed challenge tape. Entries are in verifier order
and a repeated entry uses independent coins in each set. -/
theorem transferSetSelect_observed_eq {entries : Nat} {cfg : TransferConfig}
    (Y0 Y1 : G1) (GT HT : Tom) (D : Fin entries → G1) (T : Fin entries → Tom)
    (m : Fin entries → Nat) (s : Fin entries → BLSScalar) (rho : Fin entries → TomScalar)
    (hm : ∀ j, m j < 2 ^ cfg.bx)
    (hD : ∀ j, D j = (m j : BLSScalar) • Y0 + s j • Y1)
    (hT : ∀ j, T j = (m j : TomScalar) • GT + rho j • HT)
    (hY : ∃ f : BLSScalar, Y0 = f • Y1) (hG : ∃ f : TomScalar, GT = f • HT)
    (challenges : List (Fin entries → Fin cfg.challengeBound)) :
    transferSetSelect (fun j c => transferObservedReal cfg Y0 Y1 GT HT (m j) (s j) (rho j) c.val) challenges =ᵈ
      transferSetSelect (fun j c => transferObservedSim cfg Y0 Y1 GT HT (D j) (T j) c.val) challenges :=
  transferSetSelect_eq _ _ (fun j c =>
    transferObservedReal_sim Y0 Y1 GT HT (D j) (T j) (s j) (rho j) (hm j) c.isLt (hD j) (hT j) hY hG) challenges

/-- A successful observed simulation passes the transfer verifier using the
same announcements retained in the selection trace. -/
theorem transferObservedSim_verify {cfg : TransferConfig} {Y0 Y1 : G1} {GT HT : Tom}
    {D : G1} {T : Tom} {c : Nat} (hc : c < cfg.challengeBound)
    {K : G1 × Tom} {reply : TransferPayload}
    (h : (K, some reply) ∈ support (transferObservedSim cfg Y0 Y1 GT HT D T c)) :
    TransferVerify cfg Y0 Y1 GT HT ⟨D, T, K.1, K.2⟩ (reply.response c) := by
  rw [transferObservedSim, support_map] at h
  obtain ⟨⟨z, r, t⟩, _, he⟩ := h
  change (if cfg.lower ≤ z.val then _ else _) = (K, some reply) at he
  split at he
  · rename_i hlow
    obtain ⟨rfl, hresp⟩ := Prod.mk.inj he
    obtain rfl := Option.some.inj hresp
    exact ⟨hlow, z.isLt, hc, (sub_add_cancel ..).symm, (sub_add_cancel ..).symm⟩
  · cases he

private theorem mapM_entries_supported {A B : Type} (f : A → ProbComp B) (xs : List A) {ys : List B}
    (hy : ys ∈ support (xs.mapM f)) :
    ∃ hlen : ys.length = xs.length,
      ∀ i (hi : i < xs.length), ys[i]'(hlen.symm ▸ hi) ∈ support (f xs[i]) := by
  induction xs generalizing ys with
  | nil =>
    simp [List.mapM_nil] at hy
    subst ys
    exact ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | cons a xs ih =>
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨b, hb, rest, hr, rfl⟩ := hy
    obtain ⟨hlen, entries⟩ := ih hr
    refine ⟨congrArg (· + 1) hlen, fun i hi => ?_⟩
    cases i with
    | zero => exact hb
    | succ i => exact entries i (Nat.lt_of_succ_lt_succ hi)

private theorem option_success_entries {A B : Type} {xs : List (A × Option B)} {out : List B}
    (h : xs.mapM Prod.snd = some out) :
    ∃ hlen : out.length = xs.length, ∀ i (hi : i < xs.length),
      (xs[i].1, some (out[i]'(hlen.symm ▸ hi))) = xs[i] := by
  induction xs generalizing out with
  | nil =>
    cases h
    exact ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | cons x xs ih =>
    cases hs : x.2 with
    | none => simp [List.mapM_cons, hs] at h
    | some b =>
      cases ht : xs.mapM Prod.snd with
      | none => simp [List.mapM_cons, hs, ht] at h
      | some rest =>
        simp [List.mapM_cons, hs, ht] at h
        subst out
        obtain ⟨hlen, entries⟩ := ih ht
        refine ⟨congrArg (· + 1) hlen, fun i hi => ?_⟩
        cases i with
        | zero => exact Prod.ext rfl hs.symm
        | succ i => exact entries i (Nat.lt_of_succ_lt_succ hi)

private theorem transferSet_supported {G1 Tom : Type} {entries : Nat}
    (entry : Fin entries → ProbComp (ObservedTransferEntry G1 Tom))
    {obs : List (ObservedTransferEntry G1 Tom)} (hobs : obs ∈ support ((List.finRange entries).mapM entry))
    {responses : List TransferPayload} (hs : obs.mapM Prod.snd = some responses) :
    ∃ (first : Fin entries → G1 × Tom) (response : Fin entries → TransferPayload),
      obs.map Prod.fst = List.ofFn first ∧ responses = List.ofFn response ∧
      ∀ j, (first j, some (response j)) ∈ support (entry j) := by
  obtain ⟨hlen, hobsEach⟩ := mapM_entries_supported entry (List.finRange entries) hobs
  rw [List.length_finRange] at hlen
  obtain ⟨hresponse, hreplyEach⟩ := option_success_entries hs
  let first (j : Fin entries) := (obs[j.val]'(hlen.symm ▸ j.isLt)).1
  let response (j : Fin entries) := responses[j.val]'((hresponse.trans hlen).symm ▸ j.isLt)
  refine ⟨first, response, ?_, ?_, ?_⟩
  · apply List.ext_get (by simp [hlen])
    intro i hi hj
    change (obs.map Prod.fst)[i] = (List.ofFn first)[i]
    simp [first]
  · apply List.ext_get (by simp [hresponse, hlen])
    intro i hi hj
    rw [List.get_ofFn]
    rfl
  · intro j
    have ho := hobsEach j.val ((List.length_finRange (n := entries)).symm ▸ j.isLt)
    have hp := hreplyEach j.val (hlen.symm ▸ j.isLt)
    change (first j, some (response j)) = obs[j.val]'(hlen.symm ▸ j.isLt) at hp
    rw [hp]
    simpa using ho

/-- The selected transfer responses and the last entered first messages
come from the corresponding row of the challenge tape, in verifier order. -/
theorem transferSetSelect_success {G1 Tom : Type} {entries bound : Nat}
    (entry : Fin entries → Fin bound → ProbComp (ObservedTransferEntry G1 Tom))
    (challenges : List (Fin entries → Fin bound)) {tr : TransferSelectionView G1 Tom}
    (h : tr ∈ support (transferSetSelect entry challenges)) {responses : List TransferPayload}
    (hr : tr.selected = some responses) :
    ∃ (c : Fin entries → Fin bound) (first : Fin entries → G1 × Tom) (response : Fin entries → TransferPayload),
      0 < tr.entered.length ∧ challenges[tr.entered.length - 1]? = some c ∧
      tr.entered.getLast? = some (List.ofFn first) ∧ responses = List.ofFn response ∧
      ∀ j, (first j, some (response j)) ∈ support (entry j (c j)) := by
  induction challenges generalizing tr with
  | nil =>
    simp [transferSetSelect] at h
    subst tr
    cases hr
  | cons c tail ih =>
    simp only [transferSetSelect, mem_support_bind_iff] at h
    obtain ⟨obs, hobs, htr⟩ := h
    cases hs : obs.mapM Prod.snd with
    | none =>
      simp only [hs, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at htr
      obtain ⟨tr', ht, rfl⟩ := htr
      obtain ⟨c', first, response, hpos, hc, hlast, hresponse, hentries⟩ := ih ht hr
      refine ⟨c', first, response, by simp, ?_, ?_, hresponse, hentries⟩
      · change (c :: tail)[tr'.entered.length + 1 - 1]? = some c'
        rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hpos, List.getElem?_cons_succ]
        exact hc
      · have hn : tr'.entered ≠ [] := List.ne_nil_of_length_pos hpos
        cases ht' : tr'.entered with
        | nil => exact (hn ht').elim
        | cons a as => simpa [ht'] using hlast
    | some responses' =>
      simp only [hs, support_pure, Set.mem_singleton_iff] at htr
      subst tr
      have he := Option.some.inj hr
      subst responses'
      obtain ⟨first, response, hfirst, hresponse, hentries⟩ :=
        transferSet_supported (fun j => entry j (c j)) hobs hs
      exact ⟨c, first, response, by simp, rfl, congrArg some hfirst, hresponse, hentries⟩

/-- `draft00-shared-bit` numbers entries row-major by limb and repetition. -/
def sharedBitTransferTape {limbs : Nat} {cfg : TransferConfig}
    (challenges : List (ChallengeWords .sharedBit limbs cfg.reps cfg.bc)) :
    List (Fin (limbs * cfg.reps) → Fin cfg.challengeBound) :=
  challenges.map fun c entry => c.transfer (finProdFinEquiv.symm entry).1 (finProdFinEquiv.symm entry).2

/-- Failure-observable selection for the shared-bit profile with the exact
limb-major transfer challenge projection and public commitment list used by
`ParsedDeviceVerify`. The input tape can include every spare set. -/
theorem sharedBitTransferSelection_eq {cfg : TransferConfig} (Y0 Y1 : G1) (GT HT : Tom)
    (stmt : PublicStatement G1) (T : Fin stmt.commitments.length → Tom)
    (m : Fin stmt.commitments.length → Nat) (s : Fin stmt.commitments.length → BLSScalar)
    (rho : Fin stmt.commitments.length → TomScalar)
    (hm : ∀ j, m j < 2 ^ cfg.bx)
    (hD : ∀ j, stmt.commitments.get j = (m j : BLSScalar) • Y0 + s j • Y1)
    (hT : ∀ j, T j = (m j : TomScalar) • GT + rho j • HT)
    (hY : ∃ f : BLSScalar, Y0 = f • Y1) (hG : ∃ f : TomScalar, GT = f • HT)
    (challenges : List (ChallengeWords .sharedBit stmt.commitments.length cfg.reps cfg.bc)) :
    transferSetSelect
      (fun i c => let j := (finProdFinEquiv.symm i).1
        transferObservedReal cfg Y0 Y1 GT HT (m j) (s j) (rho j) c.val)
      (sharedBitTransferTape challenges) =ᵈ
    transferSetSelect
      (fun i c => let j := (finProdFinEquiv.symm i).1
        transferObservedSim cfg Y0 Y1 GT HT (stmt.commitments.get j) (T j) c.val)
      (sharedBitTransferTape challenges) :=
  transferSetSelect_observed_eq Y0 Y1 GT HT _ _ _ _ _ (fun j => hm (finProdFinEquiv.symm j).1)
    (fun j => hD (finProdFinEquiv.symm j).1) (fun j => hT (finProdFinEquiv.symm j).1) hY hG _

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The Tom announcement of one entry in a prepared transfer set. It is fixed
before deriving this set's binding challenge. -/
noncomputable def transferPreparedTomFirst (cfg : TransferConfig) (GT HT : Tom) : ProbComp Tom :=
  (fun mask : TransferMasks cfg => (mask.1.val : TomScalar) • GT + mask.2.2 • HT) <$>
    ($ᵗ TransferMasks cfg)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- A nonzero Tom blinding generator gives the prepared announcement's
point probability bound, even after fixing both other entry masks. -/
theorem transferPreparedTomFirst_atom_le (cfg : TransferConfig) (GT HT : Tom) (hHT : HT ≠ 0) (target : Tom) :
    Pr{let x ← transferPreparedTomFirst cfg GT HT}[x = target] ≤ (tomOrder : ℝ≥0∞)⁻¹ := by
  rw [transferPreparedTomFirst, prEvent_map]
  let event (mask : TransferMasks cfg) := (mask.1.val : TomScalar) • GT + mask.2.2 • HT = target
  change Pr{let mask ← $ᵗ TransferMasks cfg}[event mask] ≤ _
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst event fun k => ?_
  let event₂ (rr : BLSScalar × TomScalar) := (k.val : TomScalar) • GT + rr.2 • HT = target
  change Pr{let rr ← $ᵗ (BLSScalar × TomScalar)}[event₂ rr] ≤ _
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst event₂ fun _ => ?_
  let f (r : TomScalar) := (k.val : TomScalar) • GT + r • HT
  have hf : Function.Injective f := by
    intro a b he
    have he : a • HT = b • HT := add_left_cancel he
    have hzero : (a - b) • HT = 0 := by rw [sub_smul, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hHT)
  have he := SampleableType.prEvent_uniformSample_apply_eq_le hf target
  rw [Nat.card_zmod] at he
  exact he

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Two independently prepared sets match at the selected entry's Tom
announcement with probability at most `1/p`. Equal candidate tails must in
particular match at this entry, regardless of which sets selection reaches. -/
theorem transferPreparedTomFirst_collision_le (cfg : TransferConfig) (GT HT : Tom) (hHT : HT ≠ 0) :
    Pr{let z ← (transferPreparedTomFirst cfg GT HT >>= fun x => (x, ·) <$> transferPreparedTomFirst cfg GT HT)}[
      z.1 = z.2] ≤ (tomOrder : ℝ≥0∞)⁻¹ := by
  refine prEvent_bind_le_of_forall_le (transferPreparedTomFirst cfg GT HT)
    (fun x => (x, ·) <$> transferPreparedTomFirst cfg GT HT) (fun z => z.1 = z.2) ?_
  intro x
  rw [prEvent_map]
  exact (prEvent_congr _ _ _ (fun y => eq_comm (a := x) (b := y))).le.trans
    (transferPreparedTomFirst_atom_le cfg GT HT hHT x)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The selected entry's first point in each independently prepared set. -/
noncomputable def prepareTransferTomFirsts (cfg : TransferConfig) (GT HT : Tom) : Nat → ProbComp (List Tom)
  | 0 => pure []
  | n + 1 => do
    let prior ← prepareTransferTomFirsts cfg GT HT n
    let x ← transferPreparedTomFirst cfg GT HT
    pure (x :: prior)

omit [AddCommGroup G1] [Module BLSScalar G1] in
private theorem prepareTransferTomFirsts_length {cfg : TransferConfig} {GT HT : Tom} {n : Nat}
    {xs : List Tom} (hx : xs ∈ support (prepareTransferTomFirsts cfg GT HT n)) : xs.length = n := by
  induction n generalizing xs with
  | zero =>
    simp only [prepareTransferTomFirsts, support_pure, Set.mem_singleton_iff] at hx
    subst xs
    rfl
  | succ n ih =>
    simp only [prepareTransferTomFirsts, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨prior, hprior, x, _, rfl⟩ := hx
    simp only [List.length_cons, ih hprior]

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Among independently prepared transfer sets, the birthday bound applies
before any response-based set selection. Keeping only an entered subset
cannot create a collision among their selected first-point coordinates. -/
theorem prepareTransferTomFirsts_collision_le (cfg : TransferConfig) (GT HT : Tom) (hHT : HT ≠ 0) (n : Nat) :
    Pr{let xs ← prepareTransferTomFirsts cfg GT HT n}[¬ xs.Nodup] ≤
      ∑ j ∈ Finset.range n, (j : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹ := by
  classical
  induction n with
  | zero => simp [prepareTransferTomFirsts]
  | succ n ih =>
    rw [prepareTransferTomFirsts, Finset.sum_range_succ]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun ys => ¬ ys.Nodup) _
      (ε := (n : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹) ?_).trans (add_le_add ih le_rfl)
    intro ys hys hnodup
    have hlen := prepareTransferTomFirsts_length hys
    have he : ∀ x, (¬ (x :: ys).Nodup) ↔ x ∈ ys := by
      intro x
      simp only [List.nodup_cons, not_and]
      exact ⟨fun h => by_contra (fun hn => h hn (not_not.mp hnodup)), fun h h' => (h' h).elim⟩
    have hp : Pr{let x ← transferPreparedTomFirst cfg GT HT}[x ∈ ys] ≤
        n * (tomOrder : ℝ≥0∞)⁻¹ := by
      refine (prEvent_mono _ _ (fun x => ∃ a ∈ ys.toFinset, x = a) (fun x hx =>
        ⟨x, List.mem_toFinset.mpr hx, rfl⟩)).trans ?_
      refine (prEvent_exists_finset_le _ _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ ys.toFinset, (tomOrder : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun a _ => transferPreparedTomFirst_atom_le cfg GT HT hHT a
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (List.toFinset_card_le ys).trans_eq hlen
    simpa only [prEvent_norm, he] using hp

/-- A transfer first message and the private response available at the chosen challenge. -/
abbrev TransferPrepared (G1 Tom Chal : Type) := (G1 × Tom) × (Chal → Option TransferPayload)

/-- `TransferCommit` draws the first message before learning any challenge. -/
noncomputable def prepareTransferEntry (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (m : Nat) (s : BLSScalar) (rho : TomScalar) :
    ProbComp (TransferPrepared G1 Tom (Fin cfg.challengeBound)) :=
  (fun r : TransferMasks cfg =>
    (((r.1.val : BLSScalar) • Y0 + r.2.1 • Y1, (r.1.val : TomScalar) • GT + r.2.2 • HT),
      fun c : Fin cfg.challengeBound => (observedRealAt cfg Y0 Y1 GT HT m s rho c.val r).2)) <$>
        ($ᵗ TransferMasks cfg)

/-- Evaluate the response while retaining the original first message, even on abort. -/
def finalizeTransferEntry {G1 Tom Chal : Type} (c : Chal) (ready : TransferPrepared G1 Tom Chal) :
    ObservedTransferEntry G1 Tom := (ready.1, ready.2 c)

/-- Revealing one response of the prepared entry is exactly the observed real law. -/
theorem prepareTransferEntry_at (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (m : Nat) (s : BLSScalar) (rho : TomScalar) (c : Fin cfg.challengeBound) :
    finalizeTransferEntry c <$> prepareTransferEntry cfg Y0 Y1 GT HT m s rho =
      transferObservedReal cfg Y0 Y1 GT HT m s rho c.val := by
  rw [prepareTransferEntry, transferObservedReal, Functor.map_map]
  congr 1

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Independently prepare the entries in verifier order. -/
noncomputable def prepareTransferSet {entries bound : Nat}
    (entry : Fin entries → ProbComp (TransferPrepared G1 Tom (Fin bound))) :
    ProbComp (List (TransferPrepared G1 Tom (Fin entries → Fin bound))) :=
  (List.finRange entries).mapM fun j =>
    (fun p : TransferPrepared G1 Tom (Fin bound) =>
      (p.1, fun c : Fin entries → Fin bound => p.2 (c j))) <$> entry j

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Prepare all declared sets before seeing any challenge words. -/
noncomputable def prepareTransferSets {entries bound : Nat}
    (entry : Fin entries → ProbComp (TransferPrepared G1 Tom (Fin bound))) (n : Nat) :
    ProbComp (List (List (TransferPrepared G1 Tom (Fin entries → Fin bound)))) :=
  (List.replicate n ()).mapM fun _ => prepareTransferSet entry

/-- Run response-based selection on already prepared sets and fixed challenge
vectors, retaining precisely the entered first messages and the first full response. -/
def finalizeTransferSets {G1 Tom Chal : Type} :
    List (List (TransferPrepared G1 Tom Chal)) → List Chal → TransferSelectionView G1 Tom
  | ready :: rest, c :: cs =>
    let outcomes := ready.map (finalizeTransferEntry c)
    let first := ready.map Prod.fst
    match outcomes.mapM Prod.snd with
    | some replies => ⟨[first], some replies⟩
    | none =>
      let out := finalizeTransferSets rest cs
      ⟨first :: out.entered, out.selected⟩
  | _, _ => ⟨[], none⟩

private theorem map_mapM_result {A B C : Type} (l : List A) (f : A → ProbComp B) (g : B → C) :
    List.map g <$> l.mapM f = l.mapM (fun a => g <$> f a) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.mapM_cons, map_bind, bind_map_left, bind_pure_comp, Functor.map_map, List.map_cons]
    rw [← ih]
    simp only [Functor.map_map]

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem prepareTransferSet_at {entries bound : Nat}
    (entry : Fin entries → ProbComp (TransferPrepared G1 Tom (Fin bound))) (c : Fin entries → Fin bound) :
    List.map (finalizeTransferEntry c) <$> prepareTransferSet entry =
      (List.finRange entries).mapM (fun j => finalizeTransferEntry (c j) <$> entry j) := by
  simp only [prepareTransferSet, map_mapM_result, Functor.map_map]
  rfl

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Read the successful prepared transfer set in the protocol's finite index order. -/
theorem prepareTransferSet_success {entries bound : Nat}
    (entry : Fin entries → ProbComp (TransferPrepared G1 Tom (Fin bound)))
    (c : Fin entries → Fin bound) {ready : List (TransferPrepared G1 Tom (Fin entries → Fin bound))}
    (hready : ready ∈ support (prepareTransferSet entry)) {responses : List TransferPayload}
    (hs : (ready.map (finalizeTransferEntry c)).mapM Prod.snd = some responses) :
    ∃ (first : Fin entries → G1 × Tom) (response : Fin entries → TransferPayload),
      ready.map Prod.fst = List.ofFn first ∧ responses = List.ofFn response ∧
      ∀ j, (first j, some (response j)) ∈ support (finalizeTransferEntry (c j) <$> entry j) := by
  have h : ready.map (finalizeTransferEntry c) ∈
      support ((List.finRange entries).mapM fun j => finalizeTransferEntry (c j) <$> entry j) := by
    rw [← prepareTransferSet_at, support_map]
    exact ⟨ready, hready, rfl⟩
  obtain ⟨first, response, hf, hr, he⟩ := transferSet_supported _ h hs
  rw [List.map_map] at hf
  exact ⟨first, response, hf, hr, he⟩

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Each candidate was drawn independently by the same preparation. -/
theorem prepareTransferSets_supported {entries bound n : Nat}
    (entry : Fin entries → ProbComp (TransferPrepared G1 Tom (Fin bound)))
    {sets : List (List (TransferPrepared G1 Tom (Fin entries → Fin bound)))}
    (hsets : sets ∈ support (prepareTransferSets entry n))
    {ready : List (TransferPrepared G1 Tom (Fin entries → Fin bound))} (hready : ready ∈ sets) :
    ready ∈ support (prepareTransferSet entry) := by
  unfold prepareTransferSets at hsets
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hready
  obtain ⟨hlen, hs⟩ := mapM_entries_supported _ _ hsets
  rw [← he]
  exact hs i (hlen ▸ hi)

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- For a fixed challenge tape, pre-sampling every spare set gives exactly the
same returned view as drawing the sets on demand. The proof discards the
unentered independent draws after the first successful set. -/
theorem prepareTransferSets_finalize {entries bound : Nat}
    (entry : Fin entries → ProbComp (TransferPrepared G1 Tom (Fin bound)))
    (challenges : List (Fin entries → Fin bound)) :
    (fun ready => finalizeTransferSets ready challenges) <$> prepareTransferSets entry challenges.length =ᵈ
      transferSetSelect (fun j c => finalizeTransferEntry c <$> entry j) challenges := by
  induction challenges with
  | nil => simp [prepareTransferSets, finalizeTransferSets, transferSetSelect]
  | cons c cs ih =>
    simp only [prepareTransferSets, List.length_cons, List.replicate_succ, List.mapM_cons,
      map_bind, bind_pure_comp, Functor.map_map, transferSetSelect]
    rw [← prepareTransferSet_at, bind_map_left]
    refine EvalDistEq.rfl.bind fun ready => ?_
    have he : (ready.map (finalizeTransferEntry c)).map Prod.fst = ready.map Prod.fst := by
      rw [List.map_map]
      rfl
    simp only [finalizeTransferSets, he]
    cases ready.map (finalizeTransferEntry c) |>.mapM Prod.snd with
    | none =>
      simpa only [prepareTransferSets, Functor.map_map] using
        ih.map (fun v => (⟨ready.map Prod.fst :: v.entered, v.selected⟩ : TransferSelectionView G1 Tom))
    | some result => exact OracleComp.EvalDistEq.map_const _ _

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The selected collision marker is the first row's Tom announcement. -/
def preparedTomMarker {Chal : Type} (ready : List (TransferPrepared G1 Tom Chal)) : Option Tom :=
  ready.head?.map fun p => p.1.2

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem prepareTransferSet_marker {n bound : Nat}
    (entry : Fin (n + 1) → ProbComp (TransferPrepared G1 Tom (Fin bound))) :
    preparedTomMarker <$> prepareTransferSet entry =ᵈ (fun p => some p.1.2) <$> entry 0 := by
  simp only [prepareTransferSet, List.finRange_succ, List.mapM_cons, map_bind, bind_map_left, bind_pure_comp,
    Functor.map_map, preparedTomMarker, List.head?_cons, Option.map_some]
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.rfl.bind fun p => ?_
  exact OracleComp.EvalDistEq.map_const _ _

private theorem replicatePrepared_eq (cfg : TransferConfig) (GT HT : Tom) (n : Nat) :
    ((List.replicate n ()).mapM fun _ => transferPreparedTomFirst cfg GT HT) =ᵈ
      prepareTransferTomFirsts cfg GT HT n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.mapM_cons, prepareTransferTomFirsts]
    exact (OracleComp.EvalDistEq.bind_bind_swap _ _ fun x prior => pure (x :: prior)).trans
      (ih.bind_left fun prior => transferPreparedTomFirst cfg GT HT >>= fun x => pure (x :: prior))

/-- The first Tom announcement of each actual prepared spare set has the
independent collision experiment's law, with no missing first entry. -/
theorem prepareTransferSets_marker_eq {entries : Nat} {cfg : TransferConfig}
    (Y0 Y1 : G1) (GT HT : Tom) (m : Fin entries → Nat) (s : Fin entries → BLSScalar)
    (rho : Fin entries → TomScalar) (hentries : 0 < entries) (n : Nat) :
    List.map preparedTomMarker <$> prepareTransferSets
        (fun i => prepareTransferEntry cfg Y0 Y1 GT HT (m i) (s i) (rho i)) n =ᵈ
      List.map some <$> prepareTransferTomFirsts cfg GT HT n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hentries.ne'
  unfold prepareTransferSets
  rw [map_mapM_result]
  refine (listMapM_eq (g := fun (_ : Unit) => some <$> transferPreparedTomFirst cfg GT HT)
    (fun _ => ?_) (List.replicate n ())).trans ?_
  · refine (prepareTransferSet_marker _).trans ?_
    rw [prepareTransferEntry, transferPreparedTomFirst, Functor.map_map, Functor.map_map]
  · rw [← map_mapM_result]
    exact (replicatePrepared_eq cfg GT HT n).map (List.map some)

/-- The selected marker birthday bound holds on the actual prepared transfer
sets used by the local proof rather than on a separate sampler. -/
theorem prepareTransferSets_marker_collision_le {entries : Nat} {cfg : TransferConfig}
    (Y0 Y1 : G1) (GT HT : Tom) (m : Fin entries → Nat) (s : Fin entries → BLSScalar)
    (rho : Fin entries → TomScalar) (hentries : 0 < entries) (hHT : HT ≠ 0) (n : Nat) :
    Pr{let ready ← prepareTransferSets (fun i => prepareTransferEntry cfg Y0 Y1 GT HT (m i) (s i) (rho i)) n}[
      ¬ (ready.map preparedTomMarker).Nodup] ≤ ∑ j ∈ Finset.range n, (j : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹ := by
  have he := (prepareTransferSets_marker_eq (cfg := cfg) Y0 Y1 GT HT m s rho hentries n).prEvent_eq
    (fun markers => ¬ markers.Nodup)
  rw [prEvent_map, prEvent_map] at he
  rw [he]
  simpa only [List.nodup_map_iff (Option.some_injective Tom)] using prepareTransferTomFirsts_collision_le cfg GT HT hHT n

end DeviceBinding

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.NoncePointPrivacy
import DeviceBinding.PointAdditionPrivacy

/-! # The complete transcript of one fixed shared-bit scalar-multiplication round -/

namespace DeviceBinding.SMPrivacy

open OracleComp OracleSpec ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {Tom : Type} [AddCommGroup Tom] [Module TomScalar Tom]

private abbrev Blinders := TomScalar × TomScalar

/-- The first message and response as read by the mode-1 verifier. -/
abbrev Transcript (Tom : Type) := SMFirst Tom × SMResponse TomScalar

private def split {A : Type} (bit : Bool) (opened hidden : A) : A × A :=
  if bit then (hidden, opened) else (opened, hidden)

private def hiddenPoint (K : P256Point) (bit : Bool) (zeta alpha : P256Scalar) : P256Point :=
  (if bit then alpha + zeta else alpha - zeta) • K

private def pointCommit (GT HT : Tom) (P : P256Point) (rho : Blinders) : Tom × Tom :=
  tomCommitPoint GT HT (p256Coordinates P) rho

private def assemble (pair : (Tom × Tom) × (Tom × Tom)) (alpha : P256Scalar) (rho : Blinders)
    (pa : PointAdditionPrivacy.Transcript Tom) : Transcript Tom :=
  (⟨pair.1, pair.2, pa.1⟩, ⟨alpha.val, rho, pa.2⟩)

private def pureBlind (H : Tom) (r : Blinders) : Tom × Tom := (r.1 • H, r.2 • H)

private noncomputable def idealAfter (GT HT : Tom) (K : P256Point) (C_W : Tom × Tom) (bit : Bool)
    (alpha : P256Scalar) : ProbComp (Transcript Tom) := do
  let (rO, rH) ← $ᵗ (Blinders × Blinders)
  let C := split bit (pointCommit GT HT (alpha • K) rO) (pureBlind HT rH)
  assemble C alpha rO <$> PointAdditionPrivacy.sim GT HT (linkCommitments C_W C.2 C.1) (bit.toNat : TomScalar)

private noncomputable def realAfter (GT HT : Tom) (K W : P256Point) (C_W : Tom × Tom)
    (zeta : P256Scalar) (rW : Blinders) (bit : Bool) (alpha : P256Scalar) : ProbComp (Transcript Tom) := do
  let (rO, rH) ← $ᵗ (Blinders × Blinders)
  let P := split bit (alpha • K) (hiddenPoint K bit zeta alpha)
  let R := split bit rO rH
  let C := split bit (pointCommit GT HT (alpha • K) rO) (pointCommit GT HT (hiddenPoint K bit zeta alpha) rH)
  let o := smExpectedOpenings (p256Coordinates W) (p256Coordinates P.2) (p256Coordinates P.1) rW R.2 R.1
  assemble C alpha rO <$> PointAdditionPrivacy.real GT HT (linkCommitments C_W C.2 C.1) o (bit.toNat : TomScalar)

/-- The honest round samples `omega` with the three stated exclusions and
reveals the selected scalar and opening to the fixed shared-bit challenge. -/
noncomputable def real (GT HT : Tom) (K W : P256Point) (C_W : Tom × Tom)
    (zeta : P256Scalar) (rW : Blinders) (bit : Bool) : ProbComp (Transcript Tom) :=
  smResponseScalar bit zeta >>= realAfter GT HT K W C_W zeta rW bit

/-- The single round first message and the private response function prepared
before the shared-bit challenge. -/
abbrev Prepared (Tom : Type) := SMFirst Tom × (Bool → SMResponse TomScalar)

/-- `SMCommit` first draws the actual restricted `omega` and prepares both
commitments and one PA first message. Both possible response branches keep
that same first message. -/
noncomputable def prepare (GT HT : Tom) (K W : P256Point) (C_W : Tom × Tom)
    (zeta : P256Scalar) (rW : Blinders) : ProbComp (Prepared Tom) := do
  let omega ← smDrawOmega zeta
  let (rU, rV) ← $ᵗ (Blinders × Blinders)
  let U := omega • K
  let V := U - W
  let CU := pointCommit GT HT U rU
  let CV := pointCommit GT HT V rV
  let o := smExpectedOpenings (p256Coordinates W) (p256Coordinates V) (p256Coordinates U) rW rV rU
  (fun pa : PointAdditionPrivacy.Prepared Tom =>
    (⟨CU, CV, pa.1⟩, fun bit =>
      ⟨(if bit then omega - zeta else omega).val, if bit then rV else rU, pa.2 (bit.toNat : TomScalar)⟩)) <$>
        PointAdditionPrivacy.prepare GT HT (linkCommitments C_W CV CU) o

/-- Release only the selected branch with its original first message. -/
def finalize (bit : Bool) (ready : Prepared Tom) : Transcript Tom := (ready.1, ready.2 bit)

/-- Sampling before the challenge and then fixing a branch gives the previous
round distribution. In the one branch the independent blinders are exchanged. -/
theorem prepare_finalize (GT HT : Tom) {K W : P256Point} (C_W : Tom × Tom)
    (zeta : P256Scalar) (rW : Blinders) (bit : Bool) (hW : W = zeta • K) :
    finalize bit <$> prepare GT HT K W C_W zeta rW =ᵈ real GT HT K W C_W zeta rW bit := by
  unfold prepare real
  rw [map_bind, smResponseScalar_eq_map, bind_map_left]
  refine EvalDistEq.rfl.bind fun omega => ?_
  rw [map_bind]
  let pick : Blinders × Blinders → ProbComp (Transcript Tom) := fun r =>
    finalize bit <$> ((fun pa : PointAdditionPrivacy.Prepared Tom =>
      (⟨pointCommit GT HT (omega • K) r.1, pointCommit GT HT (omega • K - W) r.2, pa.1⟩, fun b =>
        ⟨(if b then omega - zeta else omega).val, if b then r.2 else r.1, pa.2 (b.toNat : TomScalar)⟩)) <$>
      PointAdditionPrivacy.prepare GT HT
        (linkCommitments C_W (pointCommit GT HT (omega • K - W) r.2) (pointCommit GT HT (omega • K) r.1))
        (smExpectedOpenings (p256Coordinates W) (p256Coordinates (omega • K - W)) (p256Coordinates (omega • K))
          rW r.2 r.1))
  change (($ᵗ (Blinders × Blinders)) >>= pick) =ᵈ realAfter GT HT K W C_W zeta rW bit
    (if bit then omega - zeta else omega)
  have hv : omega • K - W = (omega - zeta) • K := by rw [hW, sub_smul]
  cases bit with
  | false =>
    unfold realAfter
    refine EvalDistEq.rfl.bind fun r => ?_
    rcases r with ⟨rU, rV⟩
    simp [pick, finalize, split, hiddenPoint, hv, PointAdditionPrivacy.real,
      PointAdditionPrivacy.finalize, assemble, Functor.map_map]
  | true =>
    have drop := (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (Equiv.prodComm Blinders Blinders).bijective).bind_left pick
    rw [bind_map_left] at drop
    unfold realAfter
    refine drop.symm.trans (EvalDistEq.rfl.bind fun r => ?_)
    rcases r with ⟨rV, rU⟩
    simp [finalize, split, hiddenPoint, hv, PointAdditionPrivacy.real,
      PointAdditionPrivacy.finalize, assemble, Functor.map_map]

/-- The simulator samples the selected scalar and opening, hides the other
commitment behind independent blinders and simulates its point-addition proof. -/
noncomputable def sim (GT HT : Tom) (K : P256Point) (C_W : Tom × Tom) (bit : Bool) :
    ProbComp (Transcript Tom) := idealSMResponseScalar >>= idealAfter GT HT K C_W bit

private theorem smul_injective {K : P256Point} (hK : K ≠ 0) :
    Function.Injective (fun a : P256Scalar => a • K) := by
  intro a b eq
  change a • K = b • K at eq
  have hz : (a - b) • K = 0 := by rw [sub_smul, eq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hK)

private theorem affineChordFromOmega {K : P256Point} (hK : K ≠ 0) {zeta omega : P256Scalar}
    (hzeta : zeta ≠ 0) (hOmega : omega ∈ smUsableOmega zeta) :
    PAChord (p256Coordinates (zeta • K)) (p256Coordinates ((omega - zeta) • K))
      (p256Coordinates (omega • K)) := by
  obtain ⟨htwo, hz, h0⟩ : omega ≠ 2 * zeta ∧ omega ≠ zeta ∧ omega ≠ 0 := by
    simpa only [smUsableOmega, Finset.mem_erase, Finset.mem_univ, and_true] using hOmega
  have hW : zeta • K ≠ 0 := smul_ne_zero hzeta hK
  have hV : (omega - zeta) • K ≠ 0 := smul_ne_zero (sub_ne_zero.mpr hz) hK
  have hx : (p256Coordinates (zeta • K)).1 ≠ (p256Coordinates ((omega - zeta) • K)).1 := by
    intro hx
    rcases p256_affine_x_eq hW hV hx with he | he
    · have h := smul_injective hK he
      exact htwo (by linear_combination -h)
    · rw [← neg_smul] at he
      have h := smul_injective hK he
      exact h0 (by linear_combination h)
  have he : zeta • K + (omega - zeta) • K = omega • K := by
    rw [← add_smul]
    congr 1
    ring
  exact he ▸ (p256AffineChordModel.addition hW hV hx).2

private theorem affineChordFromResponse {K : P256Point} (hK : K ≠ 0) {zeta : P256Scalar}
    (hzeta : zeta ≠ 0) {bit : Bool} {alpha : P256Scalar} (ha : alpha ∈ support (smResponseScalar bit zeta)) :
    let P := split bit (alpha • K) (hiddenPoint K bit zeta alpha)
    PAChord (p256Coordinates (zeta • K)) (p256Coordinates P.2) (p256Coordinates P.1) := by
  have ha := affineChordFromOmega hK hzeta (smResponseScalar_omega ha)
  cases bit <;> simpa [split, hiddenPoint, smOmegaFromResponse] using ha

private theorem realAfter_eq (GT HT : Tom) {K W : P256Point} (C_W : Tom × Tom)
    {zeta : P256Scalar} (rW : Blinders) (bit : Bool) (alpha : P256Scalar)
    (hK : K ≠ 0) (hz : zeta ≠ 0) (hW : W = zeta • K)
    (hCW : C_W = pointCommit GT HT W rW) (hspan : ∃ t : TomScalar, GT = t • HT)
    (ha : alpha ∈ support (smResponseScalar bit zeta)) :
    realAfter GT HT K W C_W zeta rW bit alpha =ᵈ idealAfter GT HT K C_W bit alpha := by
  let O := alpha • K
  let H := hiddenPoint K bit zeta alpha
  have hChord := affineChordFromResponse hK hz ha
  let hybrid : ProbComp (Transcript Tom) := do
    let (rO, rH) ← $ᵗ (Blinders × Blinders)
    let C := split bit (pointCommit GT HT O rO) (pointCommit GT HT H rH)
    assemble C alpha rO <$> PointAdditionPrivacy.sim GT HT (linkCommitments C_W C.2 C.1) (bit.toNat : TomScalar)
  refine EvalDistEq.trans (my := hybrid) ?_ ?_
  · unfold realAfter hybrid
    refine EvalDistEq.rfl.bind fun r => ?_
    rcases r with ⟨rO, rH⟩
    apply EvalDistEq.map
    apply PointAdditionPrivacy.real_sim _ _ _ _ _ _ ?_ hspan
    · constructor <;> cases bit <;> simp [split, pointCommit, hCW, tomCommitPoint,
        linkCommitments, smExpectedOpenings]
    · rw [hW]
      exact hChord
  · obtain ⟨g, hg⟩ := hspan
    let move : Equiv.Perm (Blinders × Blinders) := Equiv.prodCongr (Equiv.refl _)
      (Equiv.addRight ((p256Coordinates H).1 * g, (p256Coordinates H).2 * g))
    let cont (r : Blinders × Blinders) :=
      let C := split bit (pointCommit GT HT O r.1) (pureBlind HT r.2)
      assemble C alpha r.1 <$> PointAdditionPrivacy.sim GT HT (linkCommitments C_W C.2 C.1) (bit.toNat : TomScalar)
    have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective move.bijective).bind_left cont
    rw [bind_map_left] at he
    unfold hybrid idealAfter
    convert he using 2
    funext r
    rcases r with ⟨rO, rH⟩
    have hc : pointCommit GT HT H rH = pureBlind HT (rH + ((p256Coordinates H).1 * g, (p256Coordinates H).2 * g)) := by
      simp only [pointCommit, tomCommitPoint, tomCommit_apply, pureBlind, hg, Prod.fst_add, Prod.snd_add,
        add_smul, mul_smul, Prod.mk.injEq]
      exact ⟨add_comm .., add_comm ..⟩
    exact congrArg (fun P =>
      let C := split bit (pointCommit GT HT O rO) P
      assemble C alpha rO <$> PointAdditionPrivacy.sim GT HT (linkCommitments C_W C.2 C.1) (bit.toNat : TomScalar)) hc

/-- The complete honest fixed-challenge round is within `2/(n−1)` of the
public simulator, with the original selected point and response equations. -/
theorem real_sim_tv (GT HT : Tom) {K W : P256Point} (C_W : Tom × Tom)
    {zeta : P256Scalar} (rW : Blinders) (bit : Bool)
    (hK : K ≠ 0) (hz : zeta ≠ 0) (hW : W = zeta • K)
    (hCW : C_W = pointCommit GT HT W rW) (hspan : ∃ t : TomScalar, GT = t • HT) :
    letI : MeasurableSpace (Transcript Tom) := ⊤
    measureETVDist (real GT HT K W C_W zeta rW bit) (sim GT HT K C_W bit) ≤
      2 / ((p256Order - 1 : Nat) : ℝ≥0∞) := by
  let : MeasurableSpace (Transcript Tom) := ⊤
  let : MeasurableSpace P256Scalar := ⊤
  have h : real GT HT K W C_W zeta rW bit =ᵈ smResponseScalar bit zeta >>= idealAfter GT HT K C_W bit :=
    OracleComp.EvalDistEq.bind_congr_of_support _ fun a ha => realAfter_eq GT HT C_W rW bit a hK hz hW hCW hspan ha
  rw [Socket.measureETVDist_congr h EvalDistEq.rfl]
  exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans (smResponseScalar_tv bit zeta)

private theorem idealAfter_verifies {GT HT : Tom} {K : P256Point} {C_W : Tom × Tom} {bit : Bool}
    {alpha : P256Scalar} (ha : alpha ≠ 0) (hK : K ≠ 0) (hGT : GT ≠ 0)
    {out : Transcript Tom} (hout : out ∈ support (idealAfter GT HT K C_W bit alpha)) :
    SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W out.1 bit.toNat (bit.toNat : TomScalar) out.2 := by
  rw [idealAfter, mem_support_bind_iff] at hout
  obtain ⟨⟨rO, rH⟩, _, hout⟩ := hout
  rw [support_map] at hout
  obtain ⟨pa, hpa, rfl⟩ := hout
  have hval : alpha.val ≠ 0 := fun hz => ha (ZMod.val_injective p256Order (hz.trans (ZMod.val_zero).symm))
  refine ⟨hval, alpha.val_lt, by cases bit <;> simp, ?_, ?_, ?_⟩
  · change (alpha.val : P256Scalar) • K ≠ 0
    rw [ZMod.natCast_zmod_val]
    exact smul_ne_zero ha hK
  · have hcast : ((alpha.val : P256Scalar)) = alpha := ZMod.natCast_zmod_val _
    cases bit <;> simp [assemble, SMFirst.selected, hcast, split, pointCommit]
  · exact PointAdditionPrivacy.sim_verify hGT hpa

/-- The selected response of an honest round verifies for either shared challenge bit. -/
theorem real_verify {GT HT : Tom} {K W : P256Point} {C_W : Tom × Tom} {zeta : P256Scalar}
    {rW : Blinders} {bit : Bool} (hK : K ≠ 0) (hGT : GT ≠ 0) (hz : zeta ≠ 0)
    (hW : W = zeta • K) (hCW : C_W = tomCommitPoint GT HT (p256Coordinates W) rW)
    (hspan : ∃ t : TomScalar, GT = t • HT) {out : Transcript Tom}
    (hout : out ∈ support (real GT HT K W C_W zeta rW bit)) :
    SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W out.1 bit.toNat (bit.toNat : TomScalar) out.2 := by
  rw [real, mem_support_bind_iff] at hout
  obtain ⟨alpha, ha, hout⟩ := hout
  rw [support_eq_of_evalDistEq (realAfter_eq GT HT C_W rW bit alpha hK hz hW hCW hspan ha)] at hout
  have hn : alpha ≠ 0 := by
    intro he
    subst alpha
    have hm := smResponseScalar_omega ha
    cases bit <;> simp [smOmegaFromResponse, smUsableOmega] at hm
  exact idealAfter_verifies hn hK hGT hout

/-- Every sample of the full fixed-bit simulator passes the exact non-batched
SM round checks. -/
theorem sim_verify {GT HT : Tom} {K : P256Point} {C_W : Tom × Tom} {bit : Bool}
    (hK : K ≠ 0) (hGT : GT ≠ 0) {out : Transcript Tom} (hout : out ∈ support (sim GT HT K C_W bit)) :
    SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W out.1 bit.toNat (bit.toNat : TomScalar) out.2 := by
  rw [sim, mem_support_bind_iff] at hout
  obtain ⟨alpha, ha, hout⟩ := hout
  exact idealAfter_verifies (idealSMResponseScalar_supported ha) hK hGT hout

private theorem rounds_tv (GT HT : Tom) {K W : P256Point} (C_W : Tom × Tom)
    {zeta : P256Scalar} (rW : Blinders) (bits : List Bool)
    (hK : K ≠ 0) (hz : zeta ≠ 0) (hW : W = zeta • K)
    (hCW : C_W = pointCommit GT HT W rW) (hspan : ∃ t : TomScalar, GT = t • HT) :
    letI : MeasurableSpace (List (Transcript Tom)) := ⊤
    measureETVDist (bits.mapM (real GT HT K W C_W zeta rW)) (bits.mapM (sim GT HT K C_W)) ≤
      bits.length * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)) := by
  let : MeasurableSpace (List (Transcript Tom)) := ⊤
  let : MeasurableSpace (Transcript Tom) := ⊤
  induction bits with
  | nil => simp [measureETVDist_self]
  | cons bit tail ih =>
    simp only [List.mapM_cons, List.length_cons]
    let b := 2 / ((p256Order - 1 : Nat) : ℝ≥0∞)
    refine (measureETVDist_bind_bind_le_add_lintegral _ _ _ _ Measurable.of_discrete Measurable.of_discrete
      (fun _ => (tail.length : ℝ≥0∞) * b) (ae_of_all _ fun x => ?_)).trans ?_
    · change measureETVDist (_ >>= (pure ∘ (x :: ·))) (_ >>= (pure ∘ (x :: ·))) ≤ _
      simp only [← map_eq_bind_pure_comp]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ih
    · calc
        _ ≤ b + (tail.length : ℝ≥0∞) * b := by
          rw [lintegral_const]
          exact add_le_add (real_sim_tv GT HT C_W rW bit hK hz hW hCW hspan)
            (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
        _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- The mode-1 `draft00-shared-bit` response list uses all 128 bits in order.
For this fixed challenge vector, independent round coins give the sum of
128 local round errors. -/
theorem sharedBitRounds_tv {limbs reps bc : Nat} (GT HT : Tom) {K W : P256Point} (C_W : Tom × Tom)
    {zeta : P256Scalar} (rW : Blinders) (words : ChallengeWords .sharedBit limbs reps bc)
    (hK : K ≠ 0) (hz : zeta ≠ 0) (hW : W = zeta • K)
    (hCW : C_W = pointCommit GT HT W rW) (hspan : ∃ t : TomScalar, GT = t • HT) :
    letI : MeasurableSpace (List (Transcript Tom)) := ⊤
    measureETVDist ((List.ofFn words.smBit).mapM (real GT HT K W C_W zeta rW))
      ((List.ofFn words.smBit).mapM (sim GT HT K C_W)) ≤
      128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)) := by
  simpa only [List.length_ofFn, Nat.cast_ofNat] using
    rounds_tv GT HT C_W rW (List.ofFn words.smBit) hK hz hW hCW hspan

/-- At each shared-bit position the simulator passes exactly the round
predicate used inside `ParsedDeviceVerify`. -/
theorem sharedBitRound_verify {limbs reps bc : Nat} {GT HT : Tom} {K : P256Point} {C_W : Tom × Tom}
    (hK : K ≠ 0) (hGT : GT ≠ 0) (words : ChallengeWords .sharedBit limbs reps bc) (i : SMRound)
    {out : Transcript Tom} (hout : out ∈ support (sim GT HT K C_W (words.smBit i))) :
    SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W out.1 (words.smBit i).toNat
      (paChallenge words i : TomScalar) out.2 := by
  have hs : (words.smBit i).toNat = paChallenge words i := by
    cases hb : words.smBit i <;> simp [paChallenge, hb]
  rw [← hs]
  exact sim_verify hK hGT hout

end DeviceBinding.SMPrivacy

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2SeparatePAFrame

/-! # Retaining the PA preparation while sampling the 128 honest SM rounds

The extra state stays inside the holder until a single actual field challenge
is available per round. Erasing it gives the original preparation exactly.
-/

open OracleComp OracleSpec

namespace DeviceBinding.AcceptedTranscript.G2.SeparatePA

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private abbrev Blinders := TomScalar × TomScalar

/-- Only the private prover keeps these two fields. -/
structure Held where
  opening : PAOpenings TomScalar
  prepared : PointAdditionPrivacy.Prepared TomPoint

structure ValidHeld (G H : TomPoint) (linked : TomPoint × TomPoint)
    (first : SMFirst TomPoint) (state : Held) : Prop where
  opens : PAOpens G H (first.paCommitments linked) state.opening
  chord : PAChord state.opening.pointA state.opening.pointB state.opening.pointS
  supported : state.prepared ∈ support (PointAdditionPrivacy.prepare G H
    (first.paCommitments linked) state.opening)
  announced : state.prepared.1 = first.pa

/-- Keep exactly the PA preparation drawn by SMCommit. There is no second PA draw. -/
noncomputable def prepareRound (G H : TomPoint) (K W : P256Point) (linked : TomPoint × TomPoint)
    (zeta : P256Scalar) (rW : Blinders) : ProbComp (SMPrivacy.Prepared TomPoint × Held) := do
  let omega ← smDrawOmega zeta
  let (rU,rV) ← $ᵗ (Blinders × Blinders)
  let U := omega • K
  let V := U - W
  let CU := tomCommitPoint G H (p256Coordinates U) rU
  let CV := tomCommitPoint G H (p256Coordinates V) rV
  let o := smExpectedOpenings (p256Coordinates W) (p256Coordinates V) (p256Coordinates U) rW rV rU
  (fun pa : PointAdditionPrivacy.Prepared TomPoint =>
    ((⟨CU, CV, pa.1⟩, fun bit =>
      ⟨(if bit then omega - zeta else omega).val, if bit then rV else rU, pa.2 (bit.toNat : TomScalar)⟩),
      ⟨o,pa⟩)) <$> PointAdditionPrivacy.prepare G H (linkCommitments linked CV CU) o

theorem prepareRound_project (G H : TomPoint) (K W : P256Point) (linked : TomPoint × TomPoint)
    (zeta : P256Scalar) (rW : Blinders) :
    Prod.fst <$> prepareRound G H K W linked zeta rW =
      SMPrivacy.prepare G H K W linked zeta rW := by
  simp only [prepareRound, SMPrivacy.prepare, map_bind, Functor.map_map]
  rfl

private theorem chord_of_draw {K : P256Point} {zeta omega : P256Scalar}
    (hK : K ≠ 0) (hz : zeta ≠ 0) (draw : omega ∈ support (smDrawOmega zeta)) :
    PAChord (p256Coordinates (zeta • K)) (p256Coordinates (omega • K - zeta • K))
      (p256Coordinates (omega • K)) := by
  have usable : omega ∈ smUsableOmega zeta := by
    rw [smDrawOmega, support_map] at draw
    obtain ⟨x, _, rfl⟩ := draw
    exact x.property
  obtain ⟨htwo, hneq, h0⟩ : omega ≠ 2 * zeta ∧ omega ≠ zeta ∧ omega ≠ 0 := by
    simpa only [smUsableOmega, Finset.mem_erase, Finset.mem_univ, and_true] using usable
  have hW : zeta • K ≠ 0 := smul_ne_zero hz hK
  have hV : (omega - zeta) • K ≠ 0 := smul_ne_zero (sub_ne_zero.mpr hneq) hK
  have hx : (p256Coordinates (zeta • K)).1 ≠ (p256Coordinates ((omega - zeta) • K)).1 := by
    intro he
    rcases p256_affine_x_eq hW hV he with eq | eq
    · have h : (zeta - (omega - zeta)) • K = 0 := by rw [sub_smul, eq, sub_self]
      have h' := (smul_eq_zero.mp h).resolve_right hK
      exact htwo (by linear_combination -h')
    · have h : (zeta + (omega - zeta)) • K = 0 := by rw [add_smul, eq, neg_add_cancel]
      have h' := (smul_eq_zero.mp h).resolve_right hK
      exact h0 (by linear_combination h')
  have chord := (p256AffineChordModel.addition hW hV hx).2
  rw [sub_smul, add_sub_cancel] at chord
  exact chord

theorem prepareRound_valid {G H : TomPoint} {K W : P256Point} {zeta : P256Scalar}
    {rW : Blinders} (hK : K ≠ 0) (hz : zeta ≠ 0) (hW : W = zeta • K)
    {r : SMPrivacy.Prepared TomPoint × Held}
    (hr : r ∈ support (prepareRound G H K W (tomCommitPoint G H (p256Coordinates W) rW) zeta rW)) :
    ValidHeld G H (tomCommitPoint G H (p256Coordinates W) rW) r.1.1 r.2 := by
  simp only [prepareRound, mem_support_bind_iff, support_map, Set.mem_image] at hr
  obtain ⟨omega, homega, ⟨rU,rV⟩, _, pa, hpa, rfl⟩ := hr
  subst W
  refine ⟨?_, ?_, hpa, rfl⟩
  · constructor <;> rfl
  · exact chord_of_draw hK hz homega

/-- The shared linked point and PA link have their original draws. Every SM
round now carries a private PA preparation alongside the projected response. -/
noncomputable def prepareLink (G H : TomPoint) (C_Q : TomPoint × TomPoint) (Q W K : P256Point)
    (h zeta : P256Scalar) (rQ : Blinders) : ProbComp (LinkSMPrivacy.Prepared TomPoint × List Held) := do
  let rW ← $ᵗ Blinders
  let C_W := tomCommitPoint G H (p256Coordinates W) rW
  let hash := p256Coordinates (deviceH p256_order_annihilates h K)
  let o := smExpectedOpenings (p256Coordinates Q) hash (p256Coordinates W) rQ (0,0) rW
  let link ← PointAdditionPrivacy.prepare G H (linkCommitments C_Q (tomCommitPoint G H hash (0,0)) C_W) o
  let rounds ← (List.replicate 128 ()).mapM fun _ => prepareRound G H K W C_W zeta rW
  pure (⟨C_W, link, rounds.map Prod.fst⟩, rounds.map Prod.snd)

private theorem list_project {A B : Type} (l : List Unit) (r : ProbComp (A × B)) :
    List.map Prod.fst <$> l.mapM (fun _ => r) = l.mapM (fun _ => Prod.fst <$> r) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.mapM_cons, map_bind, bind_map_left, bind_pure_comp, Functor.map_map, List.map_cons]
    rw [← ih]
    simp only [Functor.map_map]

theorem prepareLink_project (G H : TomPoint) (C_Q : TomPoint × TomPoint) (Q W K : P256Point)
    (h zeta : P256Scalar) (rQ : Blinders) :
    Prod.fst <$> prepareLink G H C_Q Q W K h zeta rQ =
      LinkSMPrivacy.prepare G H C_Q Q W K h zeta rQ := by
  simp only [prepareLink, LinkSMPrivacy.prepare, map_bind, map_pure, ← prepareRound_project,
    ← list_project, bind_map_left]
  rfl

private theorem valid_list {G H : TomPoint} {K W : P256Point} {zeta : P256Scalar}
    {rW : Blinders} (hK : K ≠ 0) (hz : zeta ≠ 0) (hW : W = zeta • K)
    (l : List Unit) {rs : List (SMPrivacy.Prepared TomPoint × Held)}
    (hr : rs ∈ support (l.mapM fun _ =>
      prepareRound G H K W (tomCommitPoint G H (p256Coordinates W) rW) zeta rW)) :
    List.Forall₂ (ValidHeld G H (tomCommitPoint G H (p256Coordinates W) rW))
      ((rs.map Prod.fst).map Prod.fst) (rs.map Prod.snd) := by
  induction l generalizing rs with
  | nil =>
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at hr
    subst rs
    exact .nil
  | cons u us ih =>
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨x,hx,xs,hxs,rfl⟩ := hr
    exact .cons (prepareRound_valid hK hz hW hx) (ih hxs)

private theorem mapM_length {A : Type} (l : List Unit) (r : ProbComp A) {rows : List A}
    (supported : rows ∈ support (l.mapM fun _ => r)) : rows.length = l.length := by
  induction l generalizing rows with
  | nil =>
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at supported
    subst rows
    rfl
  | cons u us ih =>
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
    obtain ⟨_,_,xs,hxs,rfl⟩ := supported
    exact congrArg Nat.succ (ih hxs)

theorem prepareLink_count {G H : TomPoint} {C_Q : TomPoint × TomPoint} {Q W K : P256Point}
    {h zeta : P256Scalar} {rQ : Blinders} {p : LinkSMPrivacy.Prepared TomPoint × List Held}
    (hp : p ∈ support (prepareLink G H C_Q Q W K h zeta rQ)) :
    p.1.rounds.length = 128 ∧ p.2.length = 128 := by
  simp only [prepareLink, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨rW, _, link, _, rounds, hr, rfl⟩ := hp
  have count : rounds.length = 128 := (mapM_length _ _ hr).trans List.length_replicate
  exact ⟨(List.length_map _).trans count, (List.length_map _).trans count⟩

theorem prepareLink_valid {G H : TomPoint} {C_Q : TomPoint × TomPoint} {Q W K : P256Point}
    {h zeta : P256Scalar} {rQ : Blinders}
    (hK : K ≠ 0) (hz : zeta ≠ 0) (hW : W = zeta • K)
    {p : LinkSMPrivacy.Prepared TomPoint × List Held}
    (hp : p ∈ support (prepareLink G H C_Q Q W K h zeta rQ)) :
    List.Forall₂ (ValidHeld G H p.1.C_W) (p.1.rounds.map Prod.fst) p.2 := by
  simp only [prepareLink, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨rW, _, link, _, rounds, hr, rfl⟩ := hp
  exact valid_list hK hz hW _ hr

/-- Recover exactly the retained state in its original Fin 128 order. -/
def heldRounds {limbs reps : Nat} {a : DeviceAnnouncements BlsG1 TomPoint limbs reps}
    (rs : List Held) (valid : List.Forall₂ (ValidHeld tomGT tomHT a.linkedPoint) (List.ofFn a.sm) rs) :
    PreparedRounds a :=
  let len : rs.length = 128 := valid.length_eq.symm.trans List.length_ofFn
  let row := fun i : SMRound => rs.get ⟨i.val, by rw [len]; exact i.isLt⟩
  let check : ∀ i, ValidHeld tomGT tomHT a.linkedPoint (a.sm i) (row i) := by
    intro i
    have hi : i.val < (List.ofFn a.sm).length := by rw [List.length_ofFn]; exact i.isLt
    have h := valid.get (i := i.val) hi (show i.val < rs.length by rw [len]; exact i.isLt)
    rw [List.get_ofFn] at h
    exact h
  { opening := fun i => (row i).opening
    prepared := fun i => (row i).prepared
    opens := fun i => (check i).opens
    chord := fun i => (check i).chord
    supported := fun i => (check i).supported
    announced := fun i => (check i).announced }

end DeviceBinding.AcceptedTranscript.G2.SeparatePA

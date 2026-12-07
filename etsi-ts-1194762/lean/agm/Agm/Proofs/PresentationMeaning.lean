-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.PresentationForgery
import Agm.Proofs.LinkProof
import Agm.Proofs.R2Psum

/-!
# Interpreting the extracted BBS and range witnesses

The BBS witness yields a signature with the issuer's actual message commitment, a candidate for
the issuer key, or a zero message commitment with an explicit generator relation. An incompatible
range witness yields an explicit relation between the two Pedersen generators.
-/

namespace Agm.Bbs

open OracleComp OracleSpec

variable {F G G2 GT CtxB CtxR Out : Type} {L k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT]
variable [DecidableEq CtxB] [DecidableEq CtxR]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq CtxB] in
/-- The witness's message list has exactly the verifier's number of BBS generators. -/
theorem msgs_length (s : Stmt F G CtxB) (w : Fin (cols s) → F) :
    (msgs s w).length = s.H.length := by
  simp [msgs, nL]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq CtxB] in
/-- The recovered message at every disclosed position is the disclosed value. -/
theorem msgs_disclosed (s : Stmt F G CtxB) (w : Fin (cols s) → F)
    (hlen : s.H.length = s.disclosed.length) (j : ℕ) (v : F)
    (h : s.disclosed.getD j none = some v) : (msgs s w).getD j 0 = v := by
  have hj : j < s.disclosed.length := by
    by_contra! hge
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hge] at h
  unfold msgs
  rw [getD_lt _ _ _ (by simp [nL, hlen, hj])]
  simp only [List.getElem_map, List.getElem_range, h, Option.getD_some]

omit [DecidableEq F] [DecidableEq G] [DecidableEq CtxB] in
/-- Public parameter alignment makes the signer's commitment the extracted BBS commitment. -/
theorem Bm_usesIssuer {schema : PresentationSchema F L} {gv : ℕ → G} {s : Stmt F G CtxB}
    (halign : UsesIssuer schema gv s) (messages : List F) :
    Bm s messages = issuerB schema.issuer gv messages := by
  obtain ⟨hp1, hq1, hh, hd, -, -⟩ := halign
  unfold Bm issuerB
  rw [hp1, hq1, hh, hd, List.zip_map_left, List.map_map]
  rfl

omit [DecidableEq F] [DecidableEq G] in
/-- A zero commitment under this issuer's generators gives a nonzero affine relation. -/
theorem issuerCommitment_relation (schema : PresentationSchema F L) {n0 nh : ℕ}
    (hwf : schema.WF n0) (g : G) (t : Fin (n0 + nh) → G) (messages : List F)
    (hz : issuerB schema.issuer (genVal g t) messages = 0) :
    let a : Option (Fin (n0 + nh)) → F := issuerB schema.issuer (fun j => genRow j) messages
    a ≠ 0 ∧ rowEval a g t = 0 := by
  dsimp only
  constructor
  · intro h
    have hp := hwf.1.2 schema.issuer.iP1 (by simp)
    let i : Fin (n0 + nh) := ⟨schema.issuer.iP1 - 1, by omega⟩
    have ha := congrFun h (some i)
    rw [issuerB_P1 hwf.1 messages i (by dsimp [i]; omega), Pi.zero_apply] at ha
    exact one_ne_zero ha
  · change rowEvalLin g t _ = 0
    rw [issuerB_map]
    simpa only [rowEvalLin, LinearMap.coe_mk, AddHom.coe_mk, rowEval_genRow] using hz

omit [DecidableEq F] [DecidableEq G] in
/-- Different openings give a nonzero affine relation at the two distinct generator positions. -/
theorem pedersenGenerator_relation (schema : PresentationSchema F L) {n0 nh : ℕ}
    (hwf : schema.WF n0) (g : G) (t : Fin (n0 + nh) → G) (a b : F) (ha : a ≠ 0)
    (hz : a • genVal g t schema.iY0 + b • genVal g t schema.iY1 = 0) :
    let row : Option (Fin (n0 + nh)) → F := a • genRow schema.iY0 + b • genRow schema.iY1
    row ≠ 0 ∧ rowEval row g t = 0 := by
  dsimp only
  obtain ⟨-, h0, h0n, h1, -, hne⟩ := hwf
  constructor
  · intro h
    let i : Fin (n0 + nh) := ⟨schema.iY0 - 1, by omega⟩
    have hne' : schema.iY0 - 1 ≠ schema.iY1 - 1 := by omega
    apply ha
    simpa [i, genRow, unitRow, show schema.iY0 ≠ 0 by omega, show schema.iY1 ≠ 0 by omega,
      hne'] using congrFun h (some i)
  · change rowEvalLin g t _ = 0
    rw [map_add, map_smul, map_smul]
    exact (by simpa only [rowEvalLin, LinearMap.coe_mk, AddHom.coe_mk, rowEval_genRow] using hz)

variable (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
variable (schema : PresentationSchema F L) {n0 nh : ℕ}
variable (ao : AnnexOut F G CtxB CtxR Out k) (wire : Fin k → Out → ℕ)

omit [DecidableEq CtxB] [DecidableEq CtxR] in
/-- Every accepted output with genuine witnesses gives either an issuer signature whose vector
satisfies the presentation, a key-recovery candidate, or an affine relation among the actual
generators. -/
theorem presentationMeaning (g : G) (x : F) (t : Fin (n0 + nh) → G)
    (hwf : schema.WF n0) (hpair : ∀ a : G, pair a bp2 = 0 → a = 0)
    (r : AlgResult (annexAt pair bp2 (x • bp2) ao))
    (hchecks : ∀ i, ((annexAt pair bp2 (x • bp2) ao).S.fs i).checks
      ((annexAt pair bp2 (x • bp2) ao).S.stmt i r.out)
      ((annexAt pair bp2 (x • bp2) ao).S.proof i r.out) = true)
    (hall : AllWitnesses (annexAt pair bp2 (x • bp2) ao) r)
    (hissuer : UsesIssuer schema (genVal g t) (ao.stmtB r.out))
    (hwire : ∀ i : Fin k, RangeWired (ao.stmtB r.out) (ao.stmtR i r.out) (wire i r.out)) :
    (∃ c, presentationSignature r = some c ∧ c.messages.length = L ∧ c.A ≠ 0 ∧
      (x + c.e) • c.A = issuerB schema.issuer (genVal g t) c.messages ∧
      PresentationSat ao wire c.messages r.out) ∨ bbsE r = some (-x) ∨
      ∃ row ∈ presentationMeaningRows schema wire r (n0 + nh), row ≠ 0 ∧ rowEval row g t = 0 := by
  let s := ao.stmtB r.out
  let pd : PairingData F G G2 GT := ⟨pair, bp2, x • bp2⟩
  let iB : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  obtain ⟨w, hw, hwrel⟩ := hall iB
  change Fin (cols s) → F at w
  have hw' : r.ext ⟨0, Nat.succ_pos k⟩ = some (.inl w) := hw
  have hwB : presentationBbsWitness r = some w := by
    unfold presentationBbsWitness
    rw [hw']
  have hB : (fs pd).checks s (ao.proofB r.out) = true := hchecks iB
  have hHL := (checks_spec pd hB).1
  obtain ⟨hopen, hmeaning⟩ := bbsMeaning pd x s (ao.proofB r.out) w rfl hpair hB hwrel
  have hb : Bm s (msgs s w) = issuerB schema.issuer (genVal g t) (msgs s w) :=
    Bm_usesIssuer hissuer _
  rcases hmeaning with hs | he | hz
  · by_cases hr : ∀ i : Fin k, ∃ offset : ℕ, offset ≤ (ao.stmtR i r.out).hi - (ao.stmtR i r.out).lo ∧
        (msgs s w).getD (s.cidx.getD (wire i r.out) 0) 0 =
          (((ao.stmtR i r.out).lo + offset : ℕ) : F)
    · left
      refine ⟨⟨msgs s w, sigA s w, wE s w⟩, ?_, ?_, hs.1, hs.2.trans hb, ?_⟩
      · simp only [presentationSignature, hwB, Option.map_some]; rfl
      · calc
          _ = s.H.length := msgs_length s w
          _ = L := by
            change (ao.stmtB r.out).H.length = L
            rw [hissuer.2.2.1, List.length_map, schema.width]
      · refine ⟨fun j v hj => msgs_disclosed s w hHL j v hj, fun i => ?_⟩
        obtain ⟨offset, hle, hmessages⟩ := hr i
        obtain ⟨hci, hd, hy0, hy1⟩ := hwire i
        refine ⟨offset, sOpen s w (wire i r.out), hle, hmessages, ?_⟩
        rw [hd, hy0, hy1]
        exact hopen (wire i r.out) hci
    · push Not at hr
      obtain ⟨i, hi⟩ := hr
      obtain ⟨wr, hwr, hwrrel⟩ := hall i.succ
      change Fin (Range.cols (ao.stmtR i r.out)) → F at wr
      have hwR : presentationRangeWitness r i = some wr := by
        simp only [presentationRangeWitness, hwr]
      obtain ⟨hci, hd, hy0, hy1⟩ := hwire i
      rcases link pd s (ao.proofB r.out) w (ao.stmtR i r.out) (ao.proofR i r.out) wr
          (wire i r.out) hB hwrel (hchecks i.succ) hwrrel hci hd hy0 hy1 with hl | hl
      · exact False.elim (hi (Range.vOf (ao.stmtR i r.out) wr) hl.1 hl.2)
      · let c := linkRel s w (ao.stmtR i r.out) wr (wire i r.out)
        right; right
        refine ⟨c.1 • genRow schema.iY0 + c.2 • genRow schema.iY1, ?_,
          pedersenGenerator_relation schema hwf g t c.1 c.2 hl.1 ?_⟩
        · simp only [presentationMeaningRows, hwB, List.mem_cons]
          right
          exact List.mem_filterMap.mpr ⟨i, by simp, by rw [hwR]; rfl⟩
        · simpa only [← hissuer.2.2.2.2.1, ← hissuer.2.2.2.2.2] using hl.2
  · right; left
    have he' : wE s w = -x := by rw [he, neg_neg]
    unfold bbsE
    rw [hw']
    exact congrArg some he'
  · right; right
    refine ⟨issuerB schema.issuer (fun j => genRow j) (msgs s w), ?_,
      issuerCommitment_relation schema hwf g t _ (hb.symm.trans hz)⟩
    simp [presentationMeaningRows, hwB, s]

end Agm.Bbs

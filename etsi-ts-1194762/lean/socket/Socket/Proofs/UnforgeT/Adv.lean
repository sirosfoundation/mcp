-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.UnforgeT.World

/-!
# P5.3 (U_T₁) Step 3: each reduction's advantage as an event of one extraction

As `Socket/Proofs/Unforge/Adv.lean`, with `fullExtractT` and the output maps of
`Socket/Proofs/UnforgeT/World.lean`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

omit [DecidableEq Chal] [Fintype Chal] in
open Classical in
/-- **a), forgery half.** -/
theorem adv_forgeT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) :
    adv (forgeExp I X.sg (rForgeT X enc issOK A E)) =
      Pr{let z ← fullExtractT X enc issOK A E}[
        SigEq X.sg (I.dom (I.pk z.1)) (I.sk z.1) (forgeOutT X z.2.2).1 (forgeOutT X z.2.2).2.1
          (forgeOutT X z.2.2).2.2 ∧
        (forgeOutT X z.2.2).1 ∉ z.2.1.map fun M i => enc (M i)] := by
  unfold adv forgeExp fullExtractT
  simp only [rForgeT_eq, simulateQ_map, StateT.run_map, fwdExtractT_world, Functor.map_map]
  simp [map_bind]

omit [DecidableEq Chal] [Fintype Chal] in
/-- **a), key half.** -/
theorem adv_keyT [DecidableEq F] (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) :
    adv (keyExp I (rKeyT X enc issOK A E)) =
      Pr{let z ← fullExtractT X enc issOK A E}[keyOutT X z.2.2 = I.sk z.1] := by
  unfold adv keyExp fullExtractT
  simp only [rKeyT_eq, simulateQ_map, StateT.run_map, fwdExtractT_world, Functor.map_map]
  simp [map_bind]

omit [DecidableEq Chal] [Fintype Chal] in
theorem selfExtractT_eq (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) :
    selfExtractT X enc issOK A E = (fun z => z.2) <$> fullExtractT X enc issOK A E := by
  unfold fullExtractT
  simp only [map_bind, map_pure, bind_pure]
  rfl

open Classical in
/-- **b).** -/
theorem adv_relT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) :
    adv (relExp (allGens X.sg X.pg) (rRelT X enc issOK A E)) =
      Pr{let z ← fullExtractT X enc issOK A E}[IsGenRel (allGens X.sg X.pg) (relOutT X z.2.2)] := by
  have h : rRelT X enc issOK A E = (fun z => relOutT X z.2.2) <$> fullExtractT X enc issOK A E := by
    unfold rRelT
    rw [selfExtractT_eq, bind_map_left, map_eq_bind_pure_comp]
    rfl
  unfold adv relExp
  rw [h]
  simp

/-- **c).** -/
theorem adv_collT [DecidableEq Msg] [DecidableEq F] [Inhabited Msg] (X : LayoutSocket F G L P S I)
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ} (E : LayoutExtractor X q₂) :
    adv (collExp enc (rCollT X enc issOK disclosed A E)) =
      Pr{let z ← fullExtractT X enc issOK A E}[(collOutT X enc disclosed z.2.1 z.2.2).1 ≠
        (collOutT X enc disclosed z.2.1 z.2.2).2 ∧ enc (collOutT X enc disclosed z.2.1 z.2.2).1 =
          enc (collOutT X enc disclosed z.2.1 z.2.2).2] := by
  have h : rCollT X enc issOK disclosed A E =
      (fun z => collOutT X enc disclosed z.2.1 z.2.2) <$> fullExtractT X enc issOK A E := by
    unfold rCollT
    rw [selfExtractT_eq, bind_map_left, map_eq_bind_pure_comp]
    rfl
  unfold adv collExp
  rw [h]
  simp

open Classical in
/-- **Plugin `p`'s events.** -/
theorem adv_brkT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (p : Fin P) :
    adv (brkExpT X p (rBrkT X enc issOK A E p)) =
      Pr{let z ← fullExtractT X enc issOK A E}[∃ s b, brkOutT X p z.2.2 = some (s, b) ∧
        (X.meaning p).breaks s b] := by
  have h : rBrkT X enc issOK A E p =
      (fun z => brkOutT X p z.2.2) <$> fullExtractT X enc issOK A E := by
    unfold rBrkT
    rw [selfExtractT_eq, bind_map_left, map_eq_bind_pure_comp]
    rfl
  unfold adv brkExpT
  rw [h]
  simp only [bind_map_left]
  refine prEvent_bind_pure_congr _ _ _ fun z => ?_
  split
  · rename_i s b e
    simp [e]
  · rename_i e
    simp [e]

end Socket

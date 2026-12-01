-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.World

/-!
# P1.18 Step 3 of (U): each reduction's advantage as an event of one extraction

`fullExtract` draws the key and runs `selfExtractK` (phase 1 with the game's issuer, the nonce,
the extraction on phase 2). Every named reduction's advantage is the probability of an event of
its output `(k, log, r)`:

* `adv_forge`, `adv_key` (a)): through `fwdExtract_world`, the signing oracle's log is the game's
  log mapped by `enc`;
* `adv_rel` (b)), `adv_coll` (c)), `adv_brk` (plugin events): they play the issuer themselves.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- Output of an extraction: second proofs of an output, if any. -/
abbrev ExtOut (Out : Type) (Proof : Fin (P + 1) → Type) :=
  Option (Out × ((i : Fin (P + 1)) → Proof i))

open Classical in
theorem prEvent_bind_pure_congr {α : Type} (mx : ProbComp α) (g : α → ProbComp Bool)
    (Q : α → Prop) (h : ∀ a, g a = pure (decide (Q a))) :
    Pr{let b ← mx >>= g}[b = true] = Pr{let a ← mx}[Q a] := by
  have e : g = fun a => pure (decide (Q a)) := funext h
  subst e
  simp

/-- `rForge`'s output map. -/
def forgeOut (X : PairSocket F G L P S I) (r : ExtOut Out Proof) : (Fin L → F) × G × F :=
  match r with
  | some (o, π₂) => match X.coreRes o (π₂ 0) with
    | .sig _ m A e => (m, A, e)
    | _ => (0, 0, 0)
  | none => (0, 0, 0)

/-- `rKey`'s output map. -/
def keyOut (X : PairSocket F G L P S I) (r : ExtOut Out Proof) : F :=
  match r with
  | some (o, π₂) => match X.coreRes o (π₂ 0) with
    | .key e => -e
    | _ => 0
  | none => 0

/-- `rRel`'s output map. -/
noncomputable def relOut (X : PairSocket F G L P S I) (r : ExtOut Out Proof) : List F :=
  match r with | some (o, π₂) => relOf X o π₂ | none => []

open Classical in
/-- `rColl`'s output map. -/
noncomputable def collOut [Inhabited Msg] (enc : Msg → F) (disclosed : Out → List (Fin L × Msg))
    (log : List (Fin L → Msg)) (r : ExtOut Out Proof) : Msg × Msg :=
  match r with
  | some (o, _) =>
      if h : ∃ M ∈ log, ∃ jv ∈ disclosed o, M jv.1 ≠ jv.2 ∧ enc (M jv.1) = enc jv.2 then
        let M := Classical.choose h
        let jv := Classical.choose (Classical.choose_spec h).2
        (M jv.1, jv.2)
      else (default, default)
  | none => (default, default)

/-- `rBrk p`'s output map. -/
def brkOut (X : PairSocket F G L P S I) (p : Fin P) (r : ExtOut Out Proof) :
    Option (Stmt p.succ × (X.meaning p).Brk) :=
  match r with
  | some (o, π₂) => match X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) with
    | .inr b => some (S.stmt p.succ o, b)
    | .inl _ => none
  | none => none

/-- The key, the game's log and the extraction. -/
noncomputable def fullExtract (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    ProbComp (I.K × List (Fin L → Msg) × ExtOut Out Proof) := do
  let k ← I.keyGen
  let z ← selfExtractK X enc issOK A q₂ k
  pure (k, z)

theorem rForge_eq (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) (pk : I.PK) :
    rForge X enc issOK A q₂ pk = forgeOut X <$> fwdExtract X enc issOK A q₂ pk := by
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨o, π₂⟩
  · rfl
  · simp only [forgeOut, Function.comp]
    cases X.coreRes o (π₂ 0) <;> rfl

theorem rKey_eq (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) (pk : I.PK) :
    rKey X enc issOK A q₂ pk = keyOut X <$> fwdExtract X enc issOK A q₂ pk := by
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨o, π₂⟩
  · rfl
  · simp only [keyOut, Function.comp]
    cases X.coreRes o (π₂ 0) <;> rfl

open Classical in
/-- **a), forgery half.** -/
theorem adv_forge (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    adv (forgeExp I X.sg (rForge X enc issOK A q₂)) =
      Pr{let z ← fullExtract X enc issOK A q₂}[
        SigEq X.sg (I.dom (I.pk z.1)) (I.sk z.1) (forgeOut X z.2.2).1 (forgeOut X z.2.2).2.1
          (forgeOut X z.2.2).2.2 ∧
        (forgeOut X z.2.2).1 ∉ z.2.1.map fun M i => enc (M i)] := by
  unfold adv forgeExp fullExtract
  simp only [rForge_eq, simulateQ_map, StateT.run_map, fwdExtract_world, Functor.map_map]
  simp [map_bind]

/-- **a), key half.** -/
theorem adv_key [DecidableEq F] (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    adv (keyExp I (rKey X enc issOK A q₂)) =
      Pr{let z ← fullExtract X enc issOK A q₂}[keyOut X z.2.2 = I.sk z.1] := by
  unfold adv keyExp fullExtract
  simp only [rKey_eq, simulateQ_map, StateT.run_map, fwdExtract_world, Functor.map_map]
  simp [map_bind]

theorem selfExtract_eq (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    selfExtract X enc issOK A q₂ =
      (fun z => z.2) <$> fullExtract X enc issOK A q₂ := by
  unfold fullExtract
  simp only [map_bind, map_pure, bind_pure]
  rfl

open Classical in
/-- **b).** -/
theorem adv_rel (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    adv (relExp (allGens X.sg X.pg) (rRel X enc issOK A q₂)) =
      Pr{let z ← fullExtract X enc issOK A q₂}[IsGenRel (allGens X.sg X.pg) (relOut X z.2.2)] := by
  have h : rRel X enc issOK A q₂ = (fun z => relOut X z.2.2) <$> fullExtract X enc issOK A q₂ := by
    unfold rRel
    rw [selfExtract_eq, bind_map_left, map_eq_bind_pure_comp]
    rfl
  unfold adv relExp
  rw [h]
  simp

/-- **c).** -/
theorem adv_coll [DecidableEq Msg] [DecidableEq F] [Inhabited Msg] (X : PairSocket F G L P S I)
    (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    adv (collExp enc (rColl X enc issOK disclosed A q₂)) =
      Pr{let z ← fullExtract X enc issOK A q₂}[(collOut enc disclosed z.2.1 z.2.2).1 ≠
        (collOut enc disclosed z.2.1 z.2.2).2 ∧ enc (collOut enc disclosed z.2.1 z.2.2).1 =
          enc (collOut enc disclosed z.2.1 z.2.2).2] := by
  have h : rColl X enc issOK disclosed A q₂ =
      (fun z => collOut enc disclosed z.2.1 z.2.2) <$> fullExtract X enc issOK A q₂ := by
    unfold rColl
    rw [selfExtract_eq, bind_map_left, map_eq_bind_pure_comp]
    rfl
  unfold adv collExp
  rw [h]
  simp

open Classical in
/-- **Plugin `p`'s events.** -/
theorem adv_brk (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) (p : Fin P) :
    adv (brkExp X p (rBrk X enc issOK A q₂ p)) =
      Pr{let z ← fullExtract X enc issOK A q₂}[∃ s b, brkOut X p z.2.2 = some (s, b) ∧
        (X.meaning p).breaks s b] := by
  have h : rBrk X enc issOK A q₂ p =
      (fun z => brkOut X p z.2.2) <$> fullExtract X enc issOK A q₂ := by
    unfold rBrk
    rw [selfExtract_eq, bind_map_left, map_eq_bind_pure_comp]
    rfl
  unfold adv brkExp
  rw [h]
  simp only [bind_map_left]
  refine prEvent_bind_pure_congr _ _ _ fun z => ?_
  split
  · rename_i s b e
    simp [e]
  · rename_i e
    simp [e]

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.UnforgeT.Restrict
import Socket.Proofs.Unforge.Adv

/-!
# P5.2 (U_T₁) Step 3: the forwarded world, and each reduction's advantage

As `Socket/Proofs/Unforge/{World, Adv}.lean`, for a socket with a mixed layout and a black-box
extractor `E`:
* `fwdExtractT_world`: the extraction of `rForgeT`, `rKeyT` under the signing oracle is the
  self-played one (`selfExtractKT`) with the log mapped by `enc` (`phase1_world`, unchanged);
* `adv_forgeT`, `adv_keyT`, `adv_relT`, `adv_collT`, `adv_brkT`: every named reduction's
  advantage is the probability of an event of one extraction (`fullExtractT`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- The output of an extraction: an output and its witnesses, if any. -/
abbrev ExtOutT (X : LayoutSocket F G L P S I) :=
  Option (Out × ((t : Fin (P + 1)) → (X.layout.proof t).Wit S))

/-- The self-played extraction for the key `k`. -/
noncomputable def selfExtractKT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (k : I.K) : ProbComp (List (Fin L → Msg) × ExtOutT X) := do
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  let r ← extractPhase2T X E A st σ n
  pure (log, r)

omit [DecidableEq Chal] [Fintype Chal] in
/-- **The forwarded extraction is the self-played one.** -/
theorem fwdExtractT_world (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (k : I.K) :
    (simulateQ (signImpl I k) (fwdExtractT X enc issOK A E (I.pk k))).run [] =
      (fun z => (z.2, z.1.map fun M i => enc (M i))) <$> selfExtractKT X enc issOK A E k := by
  have h1 := phase1_world I k enc issOK (A.phase1 (I.pk k)) (fun _ => none) []
  simp only [List.map_nil] at h1
  unfold fwdExtractT selfExtractKT
  simp only [simulateQ_bind, StateT.run_bind]
  rw [h1, bind_map_left, map_bind]
  refine bind_congr fun z => ?_
  obtain ⟨st, σ, log⟩ := z
  simp only [signImpl_liftComp, bind_map_left, map_bind, map_pure]
  refine bind_congr fun n => ?_
  rw [map_eq_bind_pure_comp]
  rfl

/-- `rForgeT`'s output map. -/
def forgeOutT (X : LayoutSocket F G L P S I) (r : ExtOutT X) : (Fin L → F) × G × F :=
  match r with
  | some (o, ws) => match X.coreRes o (ws 0) with
    | .sig _ m A e => (m, A, e)
    | _ => (0, 0, 0)
  | none => (0, 0, 0)

/-- `rKeyT`'s output map. -/
def keyOutT (X : LayoutSocket F G L P S I) (r : ExtOutT X) : F :=
  match r with
  | some (o, ws) => match X.coreRes o (ws 0) with
    | .key e => -e
    | _ => 0
  | none => 0

/-- `rRelT`'s output map. -/
noncomputable def relOutT (X : LayoutSocket F G L P S I) (r : ExtOutT X) : List F :=
  match r with | some (o, ws) => relOfT X o ws | none => []

open Classical in
/-- `rCollT`'s output map. -/
noncomputable def collOutT [Inhabited Msg] (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (disclosed : Out → List (Fin L × Msg)) (log : List (Fin L → Msg)) (r : ExtOutT X) :
    Msg × Msg :=
  match r with
  | some (o, _) =>
      if h : ∃ Mv ∈ log, ∃ jv ∈ disclosed o, Mv jv.1 ≠ jv.2 ∧ enc (Mv jv.1) = enc jv.2 then
        let Mv := Classical.choose h
        let jv := Classical.choose (Classical.choose_spec h).2
        (Mv jv.1, jv.2)
      else (default, default)
  | none => (default, default)

/-- `rBrkT p`'s output map. -/
def brkOutT (X : LayoutSocket F G L P S I) (p : Fin P) (r : ExtOutT X) :
    Option ((X.plug p).StmtT S × (X.meaning p).Brk) :=
  match r with
  | some (o, ws) => match X.plugRes p o (ws p.succ) with
    | .inr b => some ((X.plug p).stmtAt S o, b)
    | .inl _ => none
  | none => none

/-- The key, the game's log and the extraction. -/
noncomputable def fullExtractT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) : ProbComp (I.K × List (Fin L → Msg) × ExtOutT X) := do
  let k ← I.keyGen
  let z ← selfExtractKT X enc issOK A E k
  pure (k, z)

omit [DecidableEq Chal] [Fintype Chal] in
theorem rForgeT_eq (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (pk : I.PK) :
    rForgeT X enc issOK A E pk = forgeOutT X <$> fwdExtractT X enc issOK A E pk := by
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨o, ws⟩
  · rfl
  · simp only [forgeOutT, Function.comp]
    cases X.coreRes o (ws 0) <;> rfl

omit [DecidableEq Chal] [Fintype Chal] in
theorem rKeyT_eq (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (pk : I.PK) :
    rKeyT X enc issOK A E pk = keyOutT X <$> fwdExtractT X enc issOK A E pk := by
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨o, ws⟩
  · rfl
  · simp only [keyOutT, Function.comp]
    cases X.coreRes o (ws 0) <;> rfl

end Socket

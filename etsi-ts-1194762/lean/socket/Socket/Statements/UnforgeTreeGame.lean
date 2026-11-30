-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S2TreeJoint
import Socket.Statements.UnforgeGame

/-!
# T0.4 The unforgeability game for a mixed layout (draft, M3 statement round)

The two-phase game of `Socket/Statements/UnforgeGame.lean` (issuance before the request nonce, in
the random-oracle model), for a socket with tree plugins (`LayoutSocket`):
- `unforgeExpT`: as `unforgeExp`, with the core at entry `X.core`, the nonce requirement on every
  entry `i : Fin M` (a tree proof's rounds included), and `SatT` (as `Sat`, with each plugin's
  statement read in its slot's form);
- the phase-1 handlers, the phase-2 prover (`phase2Prover`) and the issuer are those of the pair
  game, reused unchanged;
- the extraction is (XT)'s black-box extractor `E` (`LayoutExtractor X q₂`) on phase 2
  (`extractPhase2T`), in place of the socket extractor; `rForgeT`, `rKeyT` are `rForge`, `rKey`
  with it (issuance forwarded to the signing oracle).

Definitions only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- A black-box extractor for `X`'s layout and `q` hash queries, in (XT)'s form. -/
abbrev LayoutExtractor (X : LayoutSocket F G L P S I) (q : ℕ) : Type :=
  OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + M) → Chal) (RunOut M q Out))
    (Option (Out × ((t : Fin (P + 1)) → (X.layout.proof t).Wit S)))

/-- `Mv` satisfies output `o`'s statement (as `Sat`). -/
def SatT (X : LayoutSocket F G L P S I) (enc : Msg → F) (disclosed : Out → List (Fin L × Msg))
    (Mv : Fin L → Msg) (o : Out) : Prop :=
  (∀ jv ∈ disclosed o, Mv jv.1 = jv.2) ∧ ∀ p : Fin P, ∃ ops w,
    ops.map (fun a => some a.1) =
      (X.wire p o).map (fun b => ((X.cidx (S.stmt X.core o))[b]?).map fun j => enc (Mv j)) ∧
    List.Forall₂ (Opens X.pg) ((X.meaning p).commits ((X.plug p).stmtAt S o)) ops ∧
    (X.meaning p).rel ((X.plug p).stmtAt S o) ops w

open Classical in
/-- **The unforgeability game for a mixed layout** (as `unforgeExp`). -/
noncomputable def unforgeExpT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin M) → Stmt i → Nonce → Prop)
    (disclosed : Out → List (Fin L × Msg)) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) :
    ProbComp Bool := do
  let k ← I.keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  let (o, σ') ← (simulateQ roImpl (A.phase2 st n)).run σ
  let (ω, _) ← (seqFin fun i => roStep (S.hashOf i o)).run σ'
  pure (decide (S.accepts o ω = true ∧ X.pkOf (S.stmt X.core o) = I.pk k ∧
    (∀ i, binds i (S.stmt i o) n) ∧ ¬ ∃ Mv ∈ log, SatT X enc disclosed Mv o))

/-- (XT)'s extractor `E` on phase 2. -/
noncomputable def extractPhase2T (X : LayoutSocket F G L P S I) {PK : Type} {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (A : UnfAdv H Chal F G Msg Nonce Out PK L) (st : A.St)
    (σ : Cache H Chal) (n : Nonce) :
    ProbComp (Option (Out × ((t : Fin (P + 1)) → (X.layout.proof t).Wit S))) :=
  Prod.fst <$> Rewinding.fixedTape.attempt (posRun S (phase2Prover A st σ n) q₂) E

/-- The extraction inside a reduction against a): phase 1 forwarded, the nonce, phase 2
extracted by `E`. -/
noncomputable def fwdExtractT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (pk : I.PK) : OracleComp (unifSpec + SignSpec F G L)
      (Option (Out × ((t : Fin (P + 1)) → (X.layout.proof t).Wit S))) := do
  let (st, σ) ← (simulateQ (phase1Fwd enc issOK) (A.phase1 pk)).run (fun _ => none)
  let n ← liftComp ($ᵗ Nonce) (unifSpec + SignSpec F G L)
  liftComp (extractPhase2T X E A st σ n) (unifSpec + SignSpec F G L)

/-- **`rForgeT`** (a), forgery half): the core's solution of the signature equation. -/
noncomputable def rForgeT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (pk : I.PK) :
    OracleComp (unifSpec + SignSpec F G L) ((Fin L → F) × G × F) := do
  match ← fwdExtractT X enc issOK A E pk with
  | some (o, ws) => match X.coreRes o (ws 0) with
    | .sig _ m A e => pure (m, A, e)
    | _ => pure (0, 0, 0)
  | none => pure (0, 0, 0)

/-- **`rKeyT`** (a), key half): `−e` from the core's key outcome. -/
noncomputable def rKeyT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (pk : I.PK) : OracleComp (unifSpec + SignSpec F G L) F := do
  match ← fwdExtractT X enc issOK A E pk with
  | some (o, ws) => match X.coreRes o (ws 0) with
    | .key e => pure (-e)
    | _ => pure 0
  | none => pure 0

end Socket

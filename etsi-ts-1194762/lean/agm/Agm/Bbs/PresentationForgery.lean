-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.IssuanceLog

/-!
# Presentation unforgeability with issuance throughout the run

A game has a single issuer and one chosen schema width `L`, the number of signed BBS
message scalars. The presentation consists of one BBS proof and `k` linked range proofs.
The success event follows the socket game's compatibility criterion at the scalar layer.
-/

namespace Agm.Bbs

open OracleComp OracleSpec

/-- Schema width and commitment-generator positions for one issuer. -/
structure PresentationSchema (F : Type) (L : ℕ) where
  issuer : IssuerParams F
  width : issuer.iH.length = L
  iY0 : ℕ
  iY1 : ℕ

/-- Public generators use the original issuer positions. The two commitment generators occupy
distinct independent generator slots. -/
def PresentationSchema.WF {F : Type} {L : ℕ} (schema : PresentationSchema F L) (n0 : ℕ) : Prop :=
  schema.issuer.WF n0 ∧ 1 ≤ schema.iY0 ∧ schema.iY0 ≤ n0 ∧ 1 ≤ schema.iY1 ∧ schema.iY1 ≤ n0 ∧
    schema.iY0 ≠ schema.iY1

/-- Reject requests of a different width before calling the honest issuance environment. -/
abbrev rejectWrongArity {F G Lbl κ : Type} {sp : OracleSpec κ} (L : ℕ)
    (env : Env sp G (EReq F Lbl) ERep) : Env sp G (EReq F Lbl) ERep where
  σ := env.σ
  init := env.init
  step
    | .issue messages => fun st => if messages.length = L then (env.step (.issue messages)).run st
        else pure ((none, []), st)
    | .h2c l => env.step (.h2c l)
    | .coins n => env.step (.coins n)

/-- An admitted request uses the chosen schema's number of BBS message scalars. -/
def admitsArity {F Lbl H : Type} (L : ℕ) : Req H (EReq F Lbl) → Prop
  | .env (.issue messages) => messages.length = L
  | _ => True

section Statement
variable {F G CtxB CtxR Out : Type} {L k : ℕ}

/-- The BBS statement uses this issuer's generators and domain. -/
def UsesIssuer (schema : PresentationSchema F L) (gv : ℕ → G) (s : Stmt F G CtxB) : Prop :=
  s.P1 = gv schema.issuer.iP1 ∧ s.Q1 = gv schema.issuer.iQ1 ∧
  s.H = schema.issuer.iH.map gv ∧ s.domain = schema.issuer.domain ∧
  s.Y0 = gv schema.iY0 ∧ s.Y1 = gv schema.iY1

/-- The selected commitment must exist, and the range proof uses it with the same bases. -/
def RangeWired [Zero G] (s : Stmt F G CtxB) (r : Range.Stmt G CtxR) (b : ℕ) : Prop :=
  b < s.C.length ∧ r.D = s.C.getD b 0 ∧ r.Y0 = s.Y0 ∧ r.Y1 = s.Y1

/-- The issuance vector agrees with the disclosures and with openings that satisfy every
range claim at its wired signed-message index. -/
def PresentationSat [Field F] [AddCommGroup G] [Module F G] (ao : AnnexOut F G CtxB CtxR Out k)
    (wire : Fin k → Out → ℕ) (messages : List F) (o : Out) : Prop :=
  (∀ j v, (ao.stmtB o).disclosed.getD j none = some v → messages.getD j 0 = v) ∧
    ∀ i : Fin k, let r := ao.stmtR i o
      let m := messages.getD ((ao.stmtB o).cidx.getD (wire i o) 0) 0
      ∃ (offset : ℕ) (blinder : F), offset ≤ r.hi - r.lo ∧
        m = ((r.lo + offset : ℕ) : F) ∧ r.D = m • r.Y0 + blinder • r.Y1

/-- An accepted output for the fixed issuer and wiring, unsupported by every successful
issuance throughout the execution. -/
def PresentationWin [Field F] [AddCommGroup G] [Module F G] (schema : PresentationSchema F L)
    (gv : ℕ → G) (ao : AnnexOut F G CtxB CtxR Out k) (wire : Fin k → Out → ℕ)
    (accepted : Bool) (out : Out) (history : List (IssueAttempt F)) : Prop :=
  accepted = true ∧ UsesIssuer schema gv (ao.stmtB out) ∧
    (∀ i : Fin k, RangeWired (ao.stmtB out) (ao.stmtR i out) (wire i out)) ∧
    ¬ ∃ messages ∈ signedVectors history, PresentationSat ao wire messages out

end Statement

section Reductions
variable {F G G2 GT Lbl CtxB CtxR Out : Type} {L k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F]

/-- Run the honest annex game with a schema-width ingress guard and a full reply log. -/
noncomputable def fixedArityAnnexRun (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (schema : PresentationSchema F L) (n0 nh : ℕ) (genLbl : List Lbl)
    (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
    (inp : G2 → Inp) (g : G) (x : F) (t : Fin (n0 + nh) → G) :
    ProbComp (AlgResult (annexAt pair bp2 (x • bp2) ao) × LoggedAnnexState F Lbl n0 nh) :=
  let env := envH schema.issuer x n0 nh genLbl g t
  let gens := ((honestEnv (G := G) schema.issuer x n0 nh genLbl).gens g t).map Prod.fst
  algRunSt (annexAt pair bp2 (x • bp2) ao) (withIssuanceHistory (rejectWrongArity L env))
    P (inp (x • bp2)) gens

open Classical in
/-- The schema-scoped presentation game, with issuance available throughout the original
prover's execution. -/
noncomputable def presentationUnforgeExp (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (schema : PresentationSchema F L) (n0 nh : ℕ) (genLbl : List Lbl)
    (ao : AnnexOut F G CtxB CtxR Out k) (wire : Fin k → Out → ℕ) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
    (inp : G2 → Inp) (g : G) : ProbComp Bool := do
  let x ← $ᵗ F
  let y ← $ᵗ (Fin (n0 + nh) → F)
  let t := fun i => y i • g
  let (r, st) ← fixedArityAnnexRun pair bp2 schema n0 nh genLbl ao P inp g x t
  pure (decide (PresentationWin schema (genVal g t) ao wire r.acc r.out st.2))

/-- The BBS witness reported for proof zero. -/
noncomputable def presentationBbsWitness {pair : G →ₗ[F] G2 →ₗ[F] GT} {bp2 W : G2}
    {ao : AnnexOut F G CtxB CtxR Out k} (r : AlgResult (annexAt pair bp2 W ao)) :
    Option (Fin (cols (ao.stmtB r.out)) → F) :=
  match r.ext ⟨0, Nat.succ_pos k⟩ with
  | some (.inl w) => some w
  | _ => none

/-- The witness reported for a range proof. -/
noncomputable def presentationRangeWitness {pair : G →ₗ[F] G2 →ₗ[F] GT} {bp2 W : G2}
    {ao : AnnexOut F G CtxB CtxR Out k} (r : AlgResult (annexAt pair bp2 W ao)) (i : Fin k) :
    Option (Fin (Range.cols (ao.stmtR i r.out)) → F) :=
  match r.ext i.succ with
  | some (.inl w) => some w
  | _ => none

/-- A candidate for the signature-equation forgery game. -/
structure ForgeryCandidate (F G : Type) where
  messages : List F
  A : G
  e : F

/-- Read the signature candidate from the BBS proof's AGM witness. -/
noncomputable def presentationSignature {pair : G →ₗ[F] G2 →ₗ[F] GT} {bp2 W : G2}
    {ao : AnnexOut F G CtxB CtxR Out k} (r : AlgResult (annexAt pair bp2 W ao)) :
    Option (ForgeryCandidate F G) :=
  (presentationBbsWitness r).map fun w => ⟨msgs (ao.stmtB r.out) w, sigA (ao.stmtB r.out) w,
    wE (ao.stmtB r.out) w⟩

/-- The raw list oracle uses the chosen schema width and rejects all other lists. Valid
requests use the original lazily keyed issuance rule. -/
noncomputable def fixedAritySignImpl (ip : IssuerParams F) (gv : ℕ → G) (x : F) :
    QueryImpl (signSpec F G) (StateT (List F → Option F) ProbComp) := fun messages st =>
  if messages.length = ip.iH.length then (signImpl ip gv x messages).run st
  else pure (none, st)

/-- Signature success uses width, the nonzero signature equation, and a vector for which
the signing oracle returned no signature. -/
def FixedAritySignatureWin (ip : IssuerParams F) (gv : ℕ → G) (x : F)
    (cache : List F → Option F) (result : Option (ForgeryCandidate F G)) : Prop :=
  ∃ c, result = some c ∧ c.messages.length = ip.iH.length ∧ c.A ≠ 0 ∧
    (x + c.e) • c.A = issuerB ip gv c.messages ∧
    ¬ ∃ e, cache c.messages = some e ∧ x + e ≠ 0

open Classical in
/-- Chosen-message signature-equation forgery for a single fixed-width signer. The cache
identifies successful queries exactly, including exclusions for refused signatures. -/
noncomputable def fixedArityForgeExperiment (ip : IssuerParams F) (n0 nh : ℕ) (g : G) (bp2 : G2)
    (adv : G → (Fin (n0 + nh) → G) → G2 →
      OracleComp (unifSpec + signSpec F G) (Option (ForgeryCandidate F G))) : ProbComp Bool := do
  let x ← $ᵗ F
  let t ← $ᵗ (Fin (n0 + nh) → F)
  let gv := genVal g fun i : Fin n0 => t (Fin.castAdd nh i) • g
  let (result, cache) ← (simulateQ
    (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) + fixedAritySignImpl ip gv x)
    (adv g (fun i => t i • g) (x • bp2))).run fun _ => none
  pure (decide (FixedAritySignatureWin ip gv x cache result))

/-- The named reduction runs the original prover once, using the external chosen-message signing
oracle and the original extraction/verification procedures, and emits the BBS witness candidate. -/
noncomputable def presentationSignatureReduction (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (n0 nh : ℕ) (genLbl : List Lbl) (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out) (inp : G2 → Inp) :
    G → (Fin (n0 + nh) → G) → G2 →
      OracleComp (unifSpec + signSpec F G) (Option (ForgeryCandidate F G)) := fun g ts W => do
  let z ← algRunSt (annexAt pair bp2 W ao) (envS n0 nh genLbl ts) P (inp W)
    (g :: List.ofFn fun i : Fin n0 => ts (Fin.castAdd nh i))
  pure (presentationSignature z.1)

/-- Coefficient candidates from the zero BBS message commitment and from two range
commitment openings. Both are over the original initial generator coordinates. -/
noncomputable def presentationMeaningRows {pair : G →ₗ[F] G2 →ₗ[F] GT} {bp2 W : G2}
    {ao : AnnexOut F G CtxB CtxR Out k} (schema : PresentationSchema F L)
    (wire : Fin k → Out → ℕ) (r : AlgResult (annexAt pair bp2 W ao)) (n : ℕ) :
    List (Option (Fin n) → F) :=
  match presentationBbsWitness r with
  | none => []
  | some w =>
      let stmt := ao.stmtB r.out
      issuerB schema.issuer (fun j => genRow j) (msgs stmt w) ::
        (List.finRange k).filterMap fun i => (presentationRangeWitness r i).map fun wr =>
          let coefficients := linkRel stmt w (ao.stmtR i r.out) wr (wire i r.out)
          coefficients.1 • genRow schema.iY0 + coefficients.2 • genRow schema.iY1

/-- Validate a finite list of computed relation candidates against the programmed generators. -/
noncomputable def validatedMeaningRow {n : ℕ} (g : G) (t : Fin n → G)
    (rows : List (Option (Fin n) → F)) : Option (Option (Fin n) → F) :=
  if h : ∃ row ∈ rows, row ≠ 0 ∧ rowEval row g t = 0 then some (Classical.choose h) else none

/-- The relation finder for failures in message and range interpretation. It plays the
original honest issuer with the sampled key and gives the original prover one run. -/
noncomputable def presentationMeaningRelFinder (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (schema : PresentationSchema F L) (n0 nh : ℕ) (genLbl : List Lbl)
    (ao : AnnexOut F G CtxB CtxR Out k) (wire : Fin k → Out → ℕ) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
    (inp : G2 → Inp) (x : F) : AffAdversary F G (Fin (n0 + nh)) := fun g t => do
  let r ← loggedAnnexRun pair bp2 schema.issuer n0 nh genLbl ao P inp g x t
  pure ((validatedMeaningRow g t
    (presentationMeaningRows schema wire r.1 (n0 + nh))).getD 0)

end Reductions
end Agm.Bbs

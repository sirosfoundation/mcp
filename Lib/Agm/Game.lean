-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Interface
import Star.Oracle

/-!
# B0.4 The AGM+ROM game and the single-pass extractor

The prover is a certified algebraic adversary of VCV-io (`GroupModel.Interaction.Adversary`) over
the one sort G1 (`Grp G`). Its requests:
- `hash h`: the Fiat–Shamir random oracle at the hash input `h`. The request's group arguments
  are the G1 elements of `h` (C1), with their explanations. The oracle is keyed by `h` together
  with those group arguments. This is a modelling rule (C3), not a fact about the real hash: in the
  real system the octets of `h` alone define the oracle point. A request whose group arguments
  are not `groupsOf h` gets its own uniform answer at a key that no verifier and no extraction
  reads, so it only spends the query budget; for well-formed requests the model's oracle is the
  real one.
- `env r`: the environment (hash-to-curve, issuance, coins), `Env`. Its replies add G1 elements
  to the received list (the basis). The run takes place in `OracleComp sp`: `sp = unifSpec` in the
  game, and `unifSpec` plus a signing oracle inside the key-recovery reduction (R2), whose
  environment forwards issuance to that oracle.

`algRunSt` is **one run** (no rewinding):
1. the prover runs once against the handler: a lazily sampled, **non-programmed** random oracle
   (a uniform challenge at each new point; **annex assumption c)**: `hash_to_scalar` behaves as
   a random oracle, with outputs uniform in the scalar field, condition C5), which records, at
   each new well-formed point, the prover's explanations and the length of the basis at that time;
2. the verifier makes the `m` hash queries of the output `o` through the same oracle (`seqFin`,
   as Theorem A's `proveVerify`); `acc` is `S.accepts o ω`;
3. extraction reads, for each proof `i`, the explanations recorded at its hash input and calls
   the instance's `extract`.

Definitions only; no proofs.
-/

namespace Agm

open OracleComp OracleSpec GroupModel.Interaction Star

/-- Requests of the algebraic prover. -/
inductive Req (H E : Type) where
  /-- The Fiat–Shamir random oracle at a hash input. -/
  | hash (h : H)
  /-- An environment request (hash-to-curve, issuance, coins). -/
  | env (r : E)

/-- Plain replies; reply group elements travel in the message's group arguments. -/
def Reply (F : Type) {H E : Type} (ER : E → Type) : Req H E → Type
  | .hash _ => F
  | .env r => ER r

/-- Hash requests (counted by the query bound `q`). -/
def Req.isHash {H E : Type} : Req H E → Bool
  | .hash _ => true
  | .env _ => false

/-- **An algebraic prover over G1** (modelling choice M1): VCV-io's certified explained
adversary with one sort, plain input `Inp`, initial G1 inputs the honest generators. -/
abbrev AlgProver (F G : Type) [Field F] [AddCommGroup G] [Module F G] (H E : Type)
    (ER : E → Type) (Inp Out : Type) :=
  Adversary F (Grp G) Inp (Req H E) (Reply F ER) Out

/-- An environment over the oracles `sp` of the surrounding computation (`unifSpec` in the game;
`unifSpec` plus a signing oracle inside the key-recovery reduction): its state and its replies
(plain data and new G1 elements). -/
structure Env {κ : Type} (sp : OracleSpec κ) (G E : Type) (ER : E → Type) where
  σ : Type
  init : OracleComp sp σ
  step : (r : E) → StateT σ (OracleComp sp) (ER r × List G)

/-- A random-oracle entry: the challenge, and for a well-formed point first queried by the prover,
its explanations and the basis length at that time (`none` for the verifier's fresh queries). -/
structure Entry (F : Type) where
  chal : F
  expl : Option (List (List F) × ℕ)

/-- The game state: the received G1 elements, the oracle, the environment's state. -/
structure GState (F G H σ : Type) where
  basis : List G
  cache : H × List G → Option (Entry F)
  envState : σ

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out E : Type} {ER : E → Type}
variable [DecidableEq F] [DecidableEq H] [DecidableEq G]
variable {κ : Type} {sp : OracleSpec κ} [MonadLiftT ProbComp (OracleComp sp)]

/-- The game's handler: the non-programmed lazy random oracle with explanation records, and the
environment. -/
noncomputable def handler (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (env : Env sp G E ER) :
    QueryImpl (explainedSpec F (Grp G) (Req H E) (Reply F ER))
      (StateT (GState F G H env.σ) (OracleComp sp)) := by
  intro ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash h => exact fun st =>
      match st.cache (h, groups ()) with
      | some e => pure (⟨e.chal, fun _ => []⟩, st)
      | none => do
          let c ← (liftM ($ᵗ F : ProbComp F) : OracleComp sp F)
          let expl := if groups () = A.groupsOf h then some (coeffs (), st.basis.length) else none
          pure (⟨c, fun _ => []⟩,
            { st with cache := Function.update st.cache (h, groups ()) (some ⟨c, expl⟩) })
  | env r => exact fun st => do
      let ((rep, gs), σ') ← (env.step r).run st.envState
      pure (⟨rep, fun _ => gs⟩, { st with basis := st.basis ++ gs, envState := σ' })

/-- The verifier's hash query at `h` (a fresh point gets a uniform challenge and no explanation). -/
noncomputable def verifyAt (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} (h : H) :
    StateT (GState F G H σ) (OracleComp sp) F := fun st =>
  match st.cache (h, A.groupsOf h) with
  | some e => pure (e.chal, st)
  | none => do
      let c ← (liftM ($ᵗ F : ProbComp F) : OracleComp sp F)
      pure (c, { st with cache := Function.update st.cache (h, A.groupsOf h) (some ⟨c, none⟩) })

/-- The result of one run: acceptance, the output, the received elements, and per proof the
extraction result (`none`: no explanation recorded at its hash input). -/
structure AlgResult (A : AlgStarSetting F G m Stmt Proof Commit H Out) where
  acc : Bool
  out : Out
  basis : List G
  ext : (i : Fin m) → Option ((A.inst i).Wit (A.S.stmt i out) ⊕ List F)

/-- Extraction for proof `i` of `o`, from the explanations recorded at its hash input. -/
noncomputable def extractAt (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type}
    (st : GState F G H σ) (o : Out) (i : Fin m) :
    Option ((A.inst i).Wit (A.S.stmt i o) ⊕ List F) :=
  match st.cache (A.S.hashOf i o, A.groupsOf (A.S.hashOf i o)) with
  | some ⟨_, some (E, n)⟩ =>
      some ((A.inst i).extract (st.basis.take n) (A.S.stmt i o)
        ((A.S.fs i).firstMsg (A.S.stmt i o) (A.S.proof i o)) E (A.S.proof i o))
  | _ => none

/-- **One run** of the prover, the verifier and the extractor, with the final environment state. -/
noncomputable def algRunSt (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (env : Env sp G E ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp)
    (gens : List G) : OracleComp sp (AlgResult A × env.σ) := do
  let σ₀ ← env.init
  let (out, st) ← (simulateQ (handler A env) (P.main ⟨inp, fun _ => gens⟩)).run
    ⟨gens, fun _ => none, σ₀⟩
  let o := out.value.data
  let (ω, st) ← (seqFin fun i => verifyAt (sp := sp) A (A.S.hashOf i o)).run st
  pure (⟨A.S.accepts o ω, o, st.basis, fun i => extractAt A st o i⟩, st.envState)

/-- One run, without the environment state. -/
noncomputable def algRun (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (env : Env sp G E ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp)
    (gens : List G) : OracleComp sp (AlgResult A) :=
  Prod.fst <$> algRunSt A env P inp gens

/-- Witnesses of every proof of the output. -/
def AllWitnesses (A : AlgStarSetting F G m Stmt Proof Commit H Out) (r : AlgResult A) : Prop :=
  ∀ i, ∃ w, r.ext i = some (.inl w) ∧ (A.inst i).rel _ (A.S.proof i r.out) w

/-- The first **genuine** relation the extractor returned, if any: an `.inr v` with `v` an explicit
relation among the received elements (an extraction at a bad challenge may return a placeholder,
which is skipped). -/
def relOf (A : AlgStarSetting F G m Stmt Proof Commit H Out) (r : AlgResult A) : Option (List F) :=
  (List.finRange m).findSome? fun i => match r.ext i with
    | some (.inr v) => if IsRelation r.basis v then some v else none
    | _ => none

/-- An explicit relation among the received elements, read through `relOf`, so that the
reductions R1 and R2 (which read `relOf`) cover exactly this event. -/
def HasRelation (A : AlgStarSetting F G m Stmt Proof Commit H Out) (r : AlgResult A) : Prop :=
  ∃ v, relOf A r = some v

end Agm

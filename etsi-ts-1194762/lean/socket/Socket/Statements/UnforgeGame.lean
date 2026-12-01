-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S2Pair

/-!
# S0.12 The unforgeability game (two phases) and its named reductions

**Scope** (approved choice of game, WP2d): issuance happens **before the request nonce**, in the
random-oracle model. Concurrent issuance (after the nonce) is covered only in the algebraic group
model, by `annexConcrete` (`lean/agm`).

**The game** (`unforgeExp`), for a pair socket `X`, messages `Msg` with the message map `enc`
(A.6.1.2), the issuer's acceptance `issOK` of a message vector (the attribute handlers, A.7.1.5)
and the nonce space `Nonce`:
1. phase 1: the adversary gets the public key, the random oracle and the issuance oracle; an
   accepted vector `M` (`issOK M`) gets `sign k (enc ∘ M)`; **`M` is logged only when a signature
   is returned** (a refused vector is not issued);
2. the challenger draws the nonce `n` uniformly;
3. phase 2: the adversary gets `n` and the random oracle (continuing the cache) and outputs `o`;
4. it wins if the verifier accepts `o`, the core's key is `pk k`, every proof's statement binds
   `n` (`binds i`, the contract's nonce requirement), and no logged `M` satisfies `o`'s statement
   (`Sat`: `M` has the disclosed messages, and every plugin relation holds on `M`'s committed
   values).

**The nonce requirement** (contract): every proof's challenge input determines the request
nonce, directly, through an injective encoding, or through a digest; `binds i s n` says that
statement `s` of proof `i` binds `n`, and `ν i` bounds the nonces one statement binds (`ν = 1`
for direct binding; for a digest, `ν − 1` counts its collisions on the nonce path).

**The named reductions**, each built from the adversary and the socket extractor
(`Socket.socketExtractor`) on phase 2 (`phase2Prover`: phase 1's cached answers, fresh queries to
the random oracle):
- `rForge`, `rKey` (assumption a)): phase 1 with issuance **forwarded to the signing oracle**; all
  reruns share phase 1, so the oracle sees one log; they output the core's solution `(m, A, e)`,
  resp. `−e` from the key outcome;
- `rRel` (b)), `rColl` (c)), `rBrk p` (plugin `p`'s stated events): they play the issuer
  themselves and output, resp., a relation among the generators (from `B(m) = 0` or a Pedersen
  relation), a collision of `enc` (a disclosed message against a logged one), or plugin `p`'s
  failure event.

Definitions only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- The issuance oracle on message vectors. -/
abbrev IssSpec (F G Msg : Type) (L : ℕ) := ((Fin L → Msg) →ₒ Option (G × F))

/-- Phase 1's oracles: coins, the random oracle, issuance. -/
abbrev Phase1Spec (H Chal F G Msg : Type) (L : ℕ) := unifSpec + (H →ₒ Chal) + IssSpec F G Msg L

/-- **An adversary against unforgeability**: phase 1 with issuance, phase 2 with the nonce. -/
structure UnfAdv (H Chal F G Msg Nonce Out PK : Type) (L : ℕ) where
  St : Type
  phase1 : PK → OracleComp (Phase1Spec H Chal F G Msg L) St
  phase2 : St → Nonce → OracleComp (unifSpec + (H →ₒ Chal)) Out

open Classical in
/-- The game's issuer: sign `enc ∘ M` when the attribute handlers accept `M`. -/
noncomputable def gameIssue (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) (k : I.K)
    (M : Fin L → Msg) : Option (G × F) :=
  if issOK M then I.sign k (fun i => enc (M i)) else none

/-- Phase 1 run by the game: the random oracle on the cache, issuance by `issue`; a vector is
logged only when a signature is returned. -/
def phase1Impl (issue : (Fin L → Msg) → Option (G × F)) :
    QueryImpl (Phase1Spec H Chal F G Msg L) (StateT (Cache H Chal × List (Fin L → Msg)) ProbComp) :=
  fun t => match t with
    | .inl t => fun st => do
        let (v, c) ← (roImpl t).run st.1
        pure (v, (c, st.2))
    | .inr M => fun st => match issue M with
      | some sig => pure (some sig, (st.1, M :: st.2))
      | none => pure (none, st)

/-- `M` satisfies output `o`'s statement: it has the disclosed messages, and every plugin relation
holds on openings of the plugin's commitments to `M`'s committed values. -/
def Sat (X : PairSocket F G L P S I) (enc : Msg → F) (disclosed : Out → List (Fin L × Msg))
    (M : Fin L → Msg) (o : Out) : Prop :=
  (∀ jv ∈ disclosed o, M jv.1 = jv.2) ∧ ∀ p : Fin P, ∃ ops w,
    ops.map (fun a => some a.1) =
      (X.wire p o).map (fun b => ((X.cidx (S.stmt 0 o))[b]?).map fun j => enc (M j)) ∧
    List.Forall₂ (Opens X.pg) ((X.meaning p).commits (S.stmt p.succ o)) ops ∧
    (X.meaning p).rel (S.stmt p.succ o) ops w

open Classical in
/-- **The unforgeability game** (see the module docstring). -/
noncomputable def unforgeExp (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    (disclosed : Out → List (Fin L × Msg)) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) :
    ProbComp Bool := do
  let k ← I.keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  let (o, σ') ← (simulateQ roImpl (A.phase2 st n)).run σ
  let (ω, _) ← (seqFin fun i => roStep (S.hashOf i o)).run σ'
  pure (decide (S.accepts o ω = true ∧ X.pkOf (S.stmt 0 o) = I.pk k ∧
    (∀ i, binds i (S.stmt i o) n) ∧ ¬ ∃ M ∈ log, Sat X enc disclosed M o))

/-- Phase 2 as a prover of Theorem A: phase 1's cached answers, fresh queries to the oracle. -/
def cacheFirst (σ : Cache H Chal) :
    QueryImpl (unifSpec + (H →ₒ Chal)) (OracleComp (ProverSpec H Chal)) :=
  fun t => match t with
    | .inl n => liftM ((ProverSpec H Chal).query (.inl n))
    | .inr h => match σ h with
      | some c => pure c
      | none => liftM ((ProverSpec H Chal).query (.inr h))

/-- The phase-2 prover. -/
def phase2Prover {PK : Type} (A : UnfAdv H Chal F G Msg Nonce Out PK L) (st : A.St)
    (σ : Cache H Chal) (n : Nonce) : OracleComp (ProverSpec H Chal) Out :=
  simulateQ (cacheFirst σ) (A.phase2 st n)

/-- The socket extractor on phase 2. -/
noncomputable def extractPhase2 (X : PairSocket F G L P S I) {PK : Type}
    (A : UnfAdv H Chal F G Msg Nonce Out PK L) (st : A.St) (σ : Cache H Chal) (n : Nonce)
    (q₂ : ℕ) : ProbComp (Option (Out × ((i : Fin (P + 1)) → Proof i))) :=
  Prod.fst <$> socketExtractor S (fun i => (X.slot i).compat) (phase2Prover A st σ n) q₂

open Classical in
/-- Phase 1 run by a reduction against assumption a): the random oracle sampled by the
reduction, issuance forwarded to the signing oracle. -/
noncomputable def phase1Fwd (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) :
    QueryImpl (Phase1Spec H Chal F G Msg L)
      (StateT (Cache H Chal) (OracleComp (unifSpec + SignSpec F G L))) :=
  fun t => match t with
    | .inl t => fun σ => liftComp ((roImpl t).run σ) (unifSpec + SignSpec F G L)
    | .inr M => fun σ =>
        if issOK M then do
          let r ← liftM ((unifSpec + SignSpec F G L).query (.inr fun i => enc (M i)))
          pure (r, σ)
        else pure (none, σ)

/-- The extraction inside a reduction against a): phase 1 forwarded, the nonce, phase 2
extracted. -/
noncomputable def fwdExtract (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (pk : I.PK) : OracleComp (unifSpec + SignSpec F G L)
      (Option (Out × ((i : Fin (P + 1)) → Proof i))) := do
  let (st, σ) ← (simulateQ (phase1Fwd enc issOK) (A.phase1 pk)).run (fun _ => none)
  let n ← liftComp ($ᵗ Nonce) (unifSpec + SignSpec F G L)
  liftComp (extractPhase2 X A st σ n q₂) (unifSpec + SignSpec F G L)

/-- **`rForge`** (a), forgery half): the core's solution of the signature equation. -/
noncomputable def rForge (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (pk : I.PK) : OracleComp (unifSpec + SignSpec F G L) ((Fin L → F) × G × F) := do
  match ← fwdExtract X enc issOK A q₂ pk with
  | some (o, π₂) => match X.coreRes o (π₂ 0) with
    | .sig _ m A e => pure (m, A, e)
    | _ => pure (0, 0, 0)
  | none => pure (0, 0, 0)

/-- **`rKey`** (a), key half): `−e` from the core's key outcome. -/
noncomputable def rKey (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (pk : I.PK) : OracleComp (unifSpec + SignSpec F G L) F := do
  match ← fwdExtract X enc issOK A q₂ pk with
  | some (o, π₂) => match X.coreRes o (π₂ 0) with
    | .key e => pure (-e)
    | _ => pure 0
  | none => pure 0

end Socket

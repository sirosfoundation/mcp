-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S2Tree
import Star.Lift

/-!
# T0.12 The tree extractor for one-round trees (`treeAlg`)

Theorem A's star algorithm with one change per proof of the layout: at the position `j` of the
proof's entry (its first round, for a tree), it **collects `need` good children** without
replacement from `Chal \ {c j}` (`collectChildren`, Theorem A's `child`: rerun with `j` set to `x`,
the proof accepted at `j` with `x`), then **selects greedily** `sib` of them compatible with the
centre and with every value selected before (`greedySel`): one for a pair proof (`need = ell`),
`k − 1` for a one-round tree with arity `k` (`need = (k − 1)·ell`). The extraction witnesses are
built from the selected reruns (`buildWit`): a second proof, or the transcript tree with the
base's proof at leaf `0`.

`treeAlg S Lay q` is the extractor of the one-round statements (XT₁), (S2_T₁) and (U_T₁)
(`Socket/Statements/TreeOneRound.lean`), run under the fixed-tape reset policy. It reuses
`Star.LookupSpec`, `Star.look`, `Star.child`, `Star.pool`, `Star.untilFail` and VCV-io's
`Rewinding.collectChildren`, unchanged. The multi-round extractor is `treeExtractor`
(`Socket/TreeExtractor.lean`).

Definitions only; no proofs.
-/

open OracleComp OracleSpec Rewinding

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- The entry of a proof's first round (a pair proof: its entry). -/
def LayoutProof.entry? : LayoutProof M Chal Out → Option (Fin M)
  | .pair i _ => some i
  | .tree μ rnd _ _ _ _ _ _ _ => if h : 0 < μ then some (rnd ⟨0, h⟩) else none

/-- The number of good children to collect: `ell` (pair), `(k − 1)·ell` (one-round tree). -/
def LayoutProof.need : LayoutProof M Chal Out → ℕ
  | .pair _ κ => κ.ell
  | .tree μ _ ts _ _ _ _ _ _ =>
      if h : 0 < μ then (ts.arity ⟨0, h⟩ - 1) * (ts.round ⟨0, h⟩).ell else 0

/-- The number of siblings to select: `1` (pair), `k − 1` (one-round tree). -/
def LayoutProof.sib : LayoutProof M Chal Out → ℕ
  | .pair _ _ => 1
  | .tree μ _ ts _ _ _ _ _ _ => if h : 0 < μ then ts.arity ⟨0, h⟩ - 1 else 0

/-- The compatibility of the first round's challenges. -/
def LayoutProof.compat0 : LayoutProof M Chal Out → Chal → Chal → Bool
  | .pair _ κ => κ.compat
  | .tree μ _ ts _ _ _ _ _ _ => if h : 0 < μ then (ts.round ⟨0, h⟩).compat else fun _ _ => true

/-- Greedy selection: keep a value compatible with the centre `x₀` and with every value kept
before, until `r` are kept. -/
def greedySel {α : Type} (compat : Chal → Chal → Bool) (x₀ : Chal) (r : ℕ) :
    List (Chal × α) → List (Chal × α) → List (Chal × α)
  | kept, [] => kept
  | kept, y :: ys =>
      if decide (kept.length < r) && compat x₀ y.1 && kept.all fun z => compat z.1 y.1 then
        greedySel compat x₀ r (kept ++ [y]) ys
      else greedySel compat x₀ r kept ys

variable [DecidableEq Chal] [Fintype Chal] {P : ℕ} {α : Type}

/-- **One proof's round**: collect `need` good children at the position of its entry, select
`sib` compatible ones. -/
noncomputable def troundAt (idx : Fin M → α → Option (Fin P)) (ver : Fin M → α → Chal → Bool)
    (c : Fin P → Chal) (b : α) (lp : LayoutProof M Chal Out) :
    OracleComp (LookupSpec P Chal α) (Option (List (Chal × α))) :=
  match lp.entry? with
  | none => pure none
  | some i => match idx i b with
    | none => pure none
    | some j => do
        let kids ← Rewinding.collectChildren
          (fun n => (liftM (unifSpec.query n) : OracleComp (LookupSpec P Chal α) (Fin (n + 1))))
          (child idx ver i c j) lp.need (pool (c j))
        let sel := greedySel lp.compat0 (c j) lp.sib [] kids
        pure (if sel.length = lp.sib then some sel else none)

/-- **The tree algorithm**: the centre, the base, and every proof's round in order. -/
noncomputable def treeCore [SampleableType Chal] {n : ℕ} (lay : Fin n → LayoutProof M Chal Out)
    (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
    (ver : Fin M → α → Chal → Bool) :
    OracleComp (LookupSpec P Chal α)
      (Option ((Fin P → Chal) × α × (Fin n → List (Chal × α)))) := do
  let c ← liftComp ($ᵗ (Fin P → Chal)) (LookupSpec P Chal α)
  let b ← look c
  if acc c b then
    let rs ← untilFail fun t => troundAt idx ver c b (lay t)
    pure (rs.map fun rs => (c, b, rs))
  else pure none

/-- The extraction witnesses of one proof from the base output and the selected reruns. -/
def buildWit (S : StarSetting M Stmt Proof Commit H Chal Out) {q : ℕ} (o : Out)
    (kids : List (Chal × RunOut M q Out)) : (lp : LayoutProof M Chal Out) → lp.Wit S
  | .pair i _ => (kids.head?.map fun k => S.proof i k.2.out).getD (S.proof i o)
  | .tree μ _ _ _ _ _ _ _ proofOf => fun p =>
      if h : 0 < μ then
        match ((p ⟨0, h⟩ : ℕ)) with
        | 0 => proofOf o
        | i + 1 => (kids[i]?.map fun k => proofOf k.2.out).getD (proofOf o)
      else proofOf o

/-- **The extractor (XT₁)** against reruns of the positional run. -/
noncomputable def treeAlg [SampleableType Chal] (S : StarSetting M Stmt Proof Commit H Chal Out)
    {n : ℕ} (Lay : TreeLayout M Chal Out n) (q : ℕ) :
    OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + M) → Chal) (RunOut M q Out))
      (Option (Out × ((t : Fin n) → (Lay.proof t).Wit S))) :=
  Option.map (fun r => (r.2.1.out, fun t => buildWit S r.2.1.out (r.2.2 t) (Lay.proof t))) <$>
    treeCore Lay.proof (accRun S) (fun i r => r.idx i) (verRun S)

end Socket

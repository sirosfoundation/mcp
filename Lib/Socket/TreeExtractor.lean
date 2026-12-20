-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.TreeAlg

/-!
# T0.13 The tree extractor (`treeExtractor`)

The extractor of (XT′), (S2_T) and (U_T′) for layouts of pair and multi-round tree proofs, in
the manner of Attema, Fehr and Klooß's multi-round Fiat–Shamir extractor, with threshold
collection and greedy selection of compatible siblings per node.

- A proof's rounds (`LayoutProof.rounds`, in order): a pair proof is one round (one sibling,
  `ell` children to collect); a tree proof's round `r` has `k_r − 1` siblings and
  `(k_r − 1)·ell_r` children to collect, at entry `rnd r`.
- **A node** (`treeNode`) for the rounds `ρ :: R` still to branch, at a table `c` with output `b`:
  1. its own subtree for `R` at `c` (child `0`); stop if it fails;
  2. `j`, the position of round `ρ`'s entry in `b`; stop if there is none;
  3. **threshold collection**: draw without replacement from `Chal \ {c j}` until `need` children
     succeed, or the pool is exhausted; the child of `x` reruns with `j` set to `x`, requires
     round `ρ`'s entry at `j` again, and builds its subtree for `R` there;
  4. **greedy selection** (`greedySel`) of `sib` children compatible with `c j` and with each
     other; the node fails if fewer are selected.
  So a node succeeds with `need + 1` successful children (its own included) at most.
- A leaf (no round left) succeeds when every round of the proof is accepted at its own position
  (`leafOK`). A subtree is the leaf output of each path (`graft`): a list of child indices, round
  by round, `0` for the node's own run and `a + 1` for its `a`-th selected sibling.
- `treeCoreM`: the centre `c`, its output `b`; if accepted, every proof's root node at `c`, in
  order (`untilFail`).
- `treeWit`: a pair proof's second proof is its proof at the leaf `[1]`; a tree proof's witness
  maps a path `p` to the proof at the leaf `[p 0, …, p (μ − 1)]`.
- **`treeExtractor S Lay q`**: `treeCoreM` against reruns of the positional run (`Star.posRun`),
  with `acc := Star.accRun S`, run under the fixed-tape reset policy in the statements.

It reuses `Star.LookupSpec`, `Star.look`, `Star.pool`, `Star.untilFail`, VCV-io's
`Rewinding.collectChildren` and `greedySel` (`Socket/TreeAlg.lean`), unchanged.

Definitions only; no proofs.
-/

open OracleComp OracleSpec Rewinding

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- One round of a proof for the extractor: its entry, the number of siblings to select, the
number of children to collect, and the compatibility of its challenges. -/
structure RoundData (M : ℕ) (Chal : Type) where
  /-- The round's entry of the star setting. -/
  entry : Fin M
  /-- The number of siblings to select (`k − 1`). -/
  sib : ℕ
  /-- The number of successful children to collect (`(k − 1)·ell`). -/
  need : ℕ
  /-- The compatibility of the round's challenges. -/
  compat : Chal → Chal → Bool

/-- A proof's rounds, in order: a pair proof is one round with one sibling; a tree proof's round
`r` has `k_r − 1` siblings. -/
def LayoutProof.rounds : LayoutProof M Chal Out → List (RoundData M Chal)
  | .pair i κ => [⟨i, 1, κ.ell, κ.compat⟩]
  | .tree μ rnd ts _ _ _ _ _ _ => List.ofFn fun r : Fin μ =>
      ⟨rnd r, ts.arity r - 1, (ts.arity r - 1) * (ts.round r).ell, (ts.round r).compat⟩

/-- A leaf is accepted: every round of the proof is accepted at its own position. -/
def leafOK {P : ℕ} {α : Type} (R : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
    (ver : Fin M → α → Chal → Bool) (c : Fin P → Chal) (b : α) : Bool :=
  R.all fun ρ => match idx ρ.entry b with
    | some j => ver ρ.entry b (c j)
    | none => false

/-- A node's subtree from its own subtree `f0` and its selected siblings: a path starting with
`0` continues in `f0`, one starting with `a + 1` in the `a`-th sibling's. -/
def graft {α β : Type} (f0 : List ℕ → α) (sel : List (β × (List ℕ → α))) : List ℕ → α
  | [] => f0 []
  | 0 :: p => f0 p
  | (a + 1) :: p => ((sel[a]?).map fun y => y.2 p).getD (f0 p)

variable [DecidableEq Chal] [Fintype Chal] {P : ℕ} {α : Type}

/-- **A node of the extractor** for the rounds still to branch, at table `c` with output `b`
(`R₀`: all the proof's rounds; see the module docstring). -/
noncomputable def treeNode (R₀ : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
    (ver : Fin M → α → Chal → Bool) :
    List (RoundData M Chal) → (Fin P → Chal) → α →
      OracleComp (LookupSpec P Chal α) (Option (List ℕ → α))
  | [], c, b => pure (if leafOK R₀ idx ver c b then some fun _ => b else none)
  | ρ :: R, c, b => do
      let f0? ← treeNode R₀ idx ver R c b
      match f0?, idx ρ.entry b with
      | some f0, some j =>
          let kids ← Rewinding.collectChildren
            (fun n => (liftM (unifSpec.query n) : OracleComp (LookupSpec P Chal α) (Fin (n + 1))))
            (fun x => do
              let b' ← look (Function.update c j x)
              if idx ρ.entry b' = some j then
                Option.map (fun f => (x, f)) <$>
                  treeNode R₀ idx ver R (Function.update c j x) b'
              else pure none)
            ρ.need (pool (c j))
          let sel := greedySel ρ.compat (c j) ρ.sib [] kids
          pure (if sel.length = ρ.sib then some (graft f0 sel) else none)
      | _, _ => pure none

/-- **The tree algorithm**: the centre, its output, and, if accepted, every proof's root node in
order. -/
noncomputable def treeCoreM [SampleableType Chal] {n : ℕ} (rs : Fin n → List (RoundData M Chal))
    (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
    (ver : Fin M → α → Chal → Bool) :
    OracleComp (LookupSpec P Chal α) (Option ((Fin P → Chal) × α × (Fin n → List ℕ → α))) := do
  let c ← liftComp ($ᵗ (Fin P → Chal)) (LookupSpec P Chal α)
  let b ← look c
  if acc c b then
    let fs ← untilFail fun t => treeNode (rs t) idx ver (rs t) c b
    pure (fs.map fun fs => (c, b, fs))
  else pure none

/-- The extraction witnesses of one proof from its subtree. -/
def treeWit (S : StarSetting M Stmt Proof Commit H Chal Out) {q : ℕ} :
    (lp : LayoutProof M Chal Out) → (List ℕ → RunOut M q Out) → lp.Wit S
  | .pair i _, f => S.proof i (f [1]).out
  | .tree _ _ _ _ _ _ _ _ proofOf, f => fun p => proofOf (f (List.ofFn fun r => (p r : ℕ))).out

/-- **The tree extractor** against reruns of the positional run. -/
noncomputable def treeExtractor [SampleableType Chal]
    (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ} (Lay : TreeLayout M Chal Out n)
    (q : ℕ) :
    OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + M) → Chal) (RunOut M q Out))
      (Option (Out × ((t : Fin n) → (Lay.proof t).Wit S))) :=
  Option.map (fun r => (r.2.1.out, fun t => treeWit S (Lay.proof t) (r.2.2 t))) <$>
    treeCoreM (fun t => (Lay.proof t).rounds) (accRun S) (fun i r => r.idx i) (verRun S)

end Socket

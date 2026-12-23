import CredProofs.Model.TreeLayout

/-! §V and App. D.C. Linked, not stated in paper. See Evidence/Provenance.tsv. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees
namespace Socket
variable {Chal : Type}

/-- App. D.C, Socket.greedySel from the linked multi-round experiment. -/
def greedySel {α : Type} (compat : Chal → Chal → Bool) (x₀ : Chal) (r : ℕ) :
    List (Chal × α) → List (Chal × α) → List (Chal × α)
  | kept, [] => kept
  | kept, y :: ys =>
      if decide (kept.length < r) && compat x₀ y.1 && kept.all fun z => compat z.1 y.1 then
        greedySel compat x₀ r (kept ++ [y]) ys
      else greedySel compat x₀ r kept ys
end Socket

open OracleComp OracleSpec Rewinding
namespace Socket
open CredProofs.Model.Trees.Star
variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- App. D.C, Socket.RoundData from the linked multi-round experiment. -/
structure RoundData (M : ℕ) (Chal : Type) where
  entry : Fin M
  sib : ℕ
  need : ℕ
  compat : Chal → Chal → Bool

/-- App. D.C, Socket.LayoutProof.rounds from the linked multi-round experiment. -/
def LayoutProof.rounds : LayoutProof M Chal Out → List (RoundData M Chal)
  | .pair i κ => [⟨i, 1, κ.ell, κ.compat⟩]
  | .tree μ rnd ts _ _ _ _ _ _ => List.ofFn fun r : Fin μ =>
      ⟨rnd r, ts.arity r - 1, (ts.arity r - 1) * (ts.round r).ell, (ts.round r).compat⟩

/-- App. D.C, Socket.leafOK from the linked multi-round experiment. -/
def leafOK {P : ℕ} {α : Type} (R : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
    (ver : Fin M → α → Chal → Bool) (c : Fin P → Chal) (b : α) : Bool :=
  R.all fun ρ => match idx ρ.entry b with
    | some j => ver ρ.entry b (c j)
    | none => false

/-- App. D.C, Socket.graft from the linked multi-round experiment. -/
def graft {α β : Type} (f0 : List ℕ → α) (sel : List (β × (List ℕ → α))) : List ℕ → α
  | [] => f0 []
  | 0 :: p => f0 p
  | (a + 1) :: p => ((sel[a]?).map fun y => y.2 p).getD (f0 p)
variable [DecidableEq Chal] [Fintype Chal] {P : ℕ} {α : Type}

/-- App. D.C, Socket.treeNode from the linked multi-round experiment. -/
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

/-- App. D.C, Socket.treeCoreM from the linked multi-round experiment. -/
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

/-- App. D.C, Socket.treeWit from the linked multi-round experiment. -/
def treeWit (S : StarSetting M Stmt Proof Commit H Chal Out) {q : ℕ} :
    (lp : LayoutProof M Chal Out) → (List ℕ → RunOut M q Out) → lp.Wit S
  | .pair i _, f => S.proof i (f [1]).out
  | .tree _ _ _ _ _ _ _ _ proofOf, f => fun p => proofOf (f (List.ofFn fun r => (p r : ℕ))).out

/-- App. D.C, Socket.treeExtractor from the linked multi-round experiment. -/
noncomputable def treeExtractor [SampleableType Chal]
    (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ} (Lay : TreeLayout M Chal Out n)
    (q : ℕ) :
    OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + M) → Chal) (RunOut M q Out))
      (Option (Out × ((t : Fin n) → (Lay.proof t).Wit S))) :=
  Option.map (fun r => (r.2.1.out, fun t => treeWit S (Lay.proof t) (r.2.2 t))) <$>
    treeCoreM (fun t => (Lay.proof t).rounds) (accRun S) (fun i r => r.idx i) (verRun S)
end Socket

open OracleComp OracleSpec ENNReal
namespace Socket
open CredProofs.Model.Trees.Star

/-- App. D.C, Socket.treeSizeK' from the linked multi-round experiment. -/
def treeSizeK' {μ : ℕ} {Chal : Type} (ts : TreeSlot μ Chal) : ℕ :=
  ∏ r, ((ts.arity r - 1) * (ts.round r).ell + 1)
section xt
variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- App. D.C, Socket.LayoutProof.sizeK' from the linked multi-round experiment. -/
def LayoutProof.sizeK' {Chal Out : Type} : LayoutProof M Chal Out → ℕ
  | .pair _ κ => κ.ell + 1
  | .tree _ _ ts _ _ _ _ _ _ => treeSizeK' ts
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- App. D.C, Socket.TreeExtracts from the linked multi-round experiment. -/
def TreeExtracts {n : ℕ} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Lay : TreeLayout M Chal Out n)
    (E : (q : ℕ) → OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + M) → Chal)
      (RunOut M q Out)) (Option (Out × ((t : Fin n) → (Lay.proof t).Wit S)))) : Prop :=
  ∀ (q : ℕ) (Pv : OracleComp (ProverSpec H Chal) Out), IsQueryBoundP Pv (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    (Pr{let b ← starVerifyRun S Pv}[b = true] -
        (q + M) * ∑ t, (Lay.proof t).kappa (Fintype.card Chal) ≤
      Pr{let r ← Rewinding.fixedTape.attempt (posRun S Pv q) (E q)}[∃ o ws,
        r.1 = some (o, ws) ∧ S.ok o = true ∧ ∀ t, (Lay.proof t).Good S o (ws t)]) ∧
    expRuns (Rewinding.fixedTape.attempt (posRun S Pv q) (E q)) ≤
      1 + (q + M) * ∑ t, ((Lay.proof t).sizeK' - 1 : ℝ≥0∞)

/-- App. D.C, Socket.treeExtractionStatementK' from the linked multi-round experiment. -/
def treeExtractionStatementK' {n : ℕ} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Lay : TreeLayout M Chal Out n) (ℓ : ℕ) : Prop :=
  (∀ t, (Lay.proof t).Consistent S) → (∀ t, (Lay.proof t).Bounded ℓ) →
  TreeExtracts S Lay (treeExtractor S Lay)
end xt
end Socket

end CredProofs.Model.Trees

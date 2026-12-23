import CredProofs.Foundations.Tree

/-! §V and App. D.C. Linked, not stated in paper. See Evidence/Provenance.tsv. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

namespace Star

/-- App. D.C, Star.CompactFS from the linked multi-round experiment. -/
structure CompactFS (Stmt Proof Commit Chal : Type) where
  checks : Stmt → Proof → Bool
  firstMsg : Stmt → Proof → Commit
  chal : Stmt → Proof → Chal
namespace CompactFS
variable {Stmt Proof Commit Chal : Type} (fs : CompactFS Stmt Proof Commit Chal)

/-- App. D.C, Star.accepts from the linked multi-round experiment. -/
def accepts [DecidableEq Chal] (s : Stmt) (π : Proof) (ω : Chal) : Bool :=
  fs.checks s π && decide (fs.chal s π = ω)

/-- App. D.C, Star.TranscriptPair from the linked multi-round experiment. -/
def TranscriptPair (s : Stmt) (π₁ π₂ : Proof) : Prop :=
  fs.checks s π₁ = true ∧ fs.checks s π₂ = true ∧
    fs.firstMsg s π₁ = fs.firstMsg s π₂ ∧ fs.chal s π₁ ≠ fs.chal s π₂
end CompactFS

/-- App. D.C, Star.StarSetting from the linked multi-round experiment. -/
structure StarSetting (m : ℕ) (Stmt Proof Commit : Fin m → Type) (H Chal Out : Type) where
  fs : (i : Fin m) → CompactFS (Stmt i) (Proof i) (Commit i) Chal
  stmt : (i : Fin m) → Out → Stmt i
  proof : (i : Fin m) → Out → Proof i
  hashIn : (i : Fin m) → Stmt i → Commit i → H
  hashIn_inj : ∀ i s c s' c', hashIn i s c = hashIn i s' c' → s = s' ∧ c = c'
  ok : Out → Bool
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
namespace StarSetting
variable (S : StarSetting m Stmt Proof Commit H Chal Out)

/-- App. D.C, Star.hashOf from the linked multi-round experiment. -/
def hashOf (i : Fin m) (o : Out) : H :=
  S.hashIn i (S.stmt i o) ((S.fs i).firstMsg (S.stmt i o) (S.proof i o))

/-- App. D.C, Star.accepts from the linked multi-round experiment. -/
def accepts [DecidableEq Chal] (o : Out) (ω : Fin m → Chal) : Bool :=
  S.ok o && (List.finRange m).all fun i => (S.fs i).accepts (S.stmt i o) (S.proof i o) (ω i)
end StarSetting
end Star

open OracleComp OracleSpec
namespace Star

/-- App. D.C, Star.seqFin from the linked multi-round experiment. -/
def seqFin {M : Type → Type} [Monad M] {β : Type} : {n : ℕ} → (Fin n → M β) → M (Fin n → β)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
      let a ← f 0
      let rest ← seqFin fun i => f i.succ
      pure (Fin.cons a rest)
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- App. D.C, Star.ProverSpec from the linked multi-round experiment. -/
abbrev ProverSpec (H Chal : Type) := unifSpec + (H →ₒ Chal)

/-- App. D.C, Star.VSpec from the linked multi-round experiment. -/
abbrev VSpec (H Chal : Type) := unifSpec + (Unit × H →ₒ Chal)

/-- App. D.C, Star.liftImpl from the linked multi-round experiment. -/
def liftImpl : QueryImpl (ProverSpec H Chal) (OracleComp (VSpec H Chal)) :=
  fun t => match t with
    | .inl n => liftM ((VSpec H Chal).query (.inl n))
    | .inr x => liftM ((VSpec H Chal).query (.inr ((), x)))

/-- App. D.C, Star.liftProver from the linked multi-round experiment. -/
def liftProver {α : Type} (P : OracleComp (ProverSpec H Chal) α) :
    OracleComp (VSpec H Chal) α :=
  simulateQ liftImpl P

/-- App. D.C, Star.proveVerify from the linked multi-round experiment. -/
def proveVerify (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) : OracleComp (VSpec H Chal) (Out × (Fin m → Chal)) :=
  do
    let o ← liftProver P
    let ω ← seqFin fun i => (liftM ((VSpec H Chal).query (.inr ((), S.hashOf i o))) :
      OracleComp (VSpec H Chal) Chal)
    pure (o, ω)

/-- App. D.C, Star.liveRun from the linked multi-round experiment. -/
noncomputable def liveRun [DecidableEq H] (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal)
      ((Out × (Fin m → Chal)) × FiatShamir.Fork.SimState Unit H Chal) :=
  (simulateQ (FiatShamir.Fork.unifForward Unit H Chal + FiatShamir.Fork.roImpl Unit H Chal)
    (proveVerify S P)).run (∅, [])

/-- App. D.C, Star.starVerifyRun from the linked multi-round experiment. -/
noncomputable def starVerifyRun [DecidableEq H] [DecidableEq Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out) :
    OracleComp (FiatShamir.Fork.wrappedSpec Chal) Bool :=
  (fun z => S.accepts z.1.1 z.1.2) <$> liveRun S P
end Star

open OracleComp OracleSpec
namespace Star
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- App. D.C, Star.RunOut from the linked multi-round experiment. -/
structure RunOut (m q : ℕ) (Out : Type) where
  out : Out
  idx : Fin m → Option (Fin (q + m))

/-- App. D.C, Star.posAnswer from the linked multi-round experiment. -/
def posAnswer [Inhabited Chal] {n : ℕ} (c : Fin n → Chal) (t : ℕ) : Chal :=
  if h : t < n then c ⟨t, h⟩ else default

/-- App. D.C, Star.posImpl from the linked multi-round experiment. -/
def posImpl [Inhabited Chal] {n : ℕ} (c : Fin n → Chal) :
    QueryImpl (FiatShamir.Fork.wrappedSpec Chal) (StateT ℕ ProbComp) :=
  fun t => match t with
    | .inl k => StateT.lift (liftM (unifSpec.query k))
    | .inr () => do
        let t ← get
        set (t + 1)
        pure (posAnswer c t)

/-- App. D.C, Star.posIdx from the linked multi-round experiment. -/
def posIdx [DecidableEq H] {n : ℕ} (log : List (Unit × H)) (x : H) : Option (Fin n) :=
  match log.idxOf? ((), x) with
  | some k => if h : k < n then some ⟨k, h⟩ else none
  | none => none

/-- App. D.C, Star.runOut from the linked multi-round experiment. -/
def runOut [DecidableEq H] (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (z : (Out × (Fin m → Chal)) × FiatShamir.Fork.SimState Unit H Chal) : RunOut m q Out where
  out := z.1.1
  idx i := posIdx z.2.2 (S.hashOf i z.1.1)

/-- App. D.C, Star.posRun from the linked multi-round experiment. -/
noncomputable def posRun [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) (c : Fin (q + m) → Chal) :
    OracleComp unifSpec (RunOut m q Out) :=
  (fun z => runOut S q z.1) <$> (simulateQ (posImpl c) (liveRun S P)).run 0

/-- App. D.C, Star.goodAt from the linked multi-round experiment. -/
def goodAt [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (c : Fin (q + m) → Chal) (i : Fin m) (j : Fin (q + m)) (r : RunOut m q Out) : Bool :=
  decide (r.idx i = some j) && (S.fs i).accepts (S.stmt i r.out) (S.proof i r.out) (c j)

/-- App. D.C, Star.accRun from the linked multi-round experiment. -/
def accRun [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (c : Fin (q + m) → Chal) (r : RunOut m q Out) : Bool :=
  S.ok r.out && (List.finRange m).all fun i =>
    match r.idx i with | some j => goodAt S c i j r | none => false
end Star

open OracleComp OracleSpec
namespace Star

/-- App. D.C, Star.LookupSpec from the linked multi-round experiment. -/
abbrev LookupSpec (P : ℕ) (Chal α : Type) := unifSpec + Rewinding.rerunSpec (Fin P → Chal) α

/-- App. D.C, Star.untilFail from the linked multi-round experiment. -/
def untilFail {ι : Type} {spec : OracleSpec ι} {β : Type} :
    {n : ℕ} → (Fin n → OracleComp spec (Option β)) → OracleComp spec (Option (Fin n → β))
  | 0, _ => pure (some Fin.elim0)
  | _ + 1, round => do
      match ← round 0 with
      | none => pure none
      | some a => Option.map (fun rest => Fin.cons a rest) <$> untilFail fun i => round i.succ
variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P m' : ℕ} {α : Type}

/-- App. D.C, Star.pool from the linked multi-round experiment. -/
noncomputable def pool (x₀ : Chal) : List Chal := (Finset.univ.erase x₀).toList

/-- App. D.C, Star.look from the linked multi-round experiment. -/
def look (c : Fin P → Chal) : OracleComp (LookupSpec P Chal α) α :=
  liftM ((Rewinding.rerunSpec (Fin P → Chal) α).query c)

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- App. D.C, Star.verRun from the linked multi-round experiment. -/
def verRun [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (i : Fin m) (r : RunOut m q Out) (x : Chal) : Bool :=
  (S.fs i).accepts (S.stmt i r.out) (S.proof i r.out) x
open ENNReal

/-- App. D.C, Star.expRuns from the linked multi-round experiment. -/
noncomputable def expRuns {α : Type} (mx : OracleComp unifSpec (α × ℕ)) : ℝ≥0∞ :=
  ∑' n : ℕ, (n : ℝ≥0∞) * Pr{let k ← Prod.snd <$> mx}[k = n]
end Star

end CredProofs.Model.Trees

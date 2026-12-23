import Spec
import Lean

/-! Consumer examples run with every other first-party object absent. -/
open Lean Spec ENNReal OracleComp OracleSpec
section
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (a : Core F R U G Context L N)
    (f : Family F R U G Context L N P) (dummy : F)

#check fun (p : Policy U a.Setup (CoreInput F G Context a.Key L N) a.Proof
    (CredentialWitness F a.Auth R L N)) (α δ : ℝ≥0∞) => (a.system c p).Laws α δ
#check fun (p : f.Policies) (ε δ : Fin P → ℝ≥0∞) =>
  ∀ j, (f.member c p j).Laws (ε j) (δ j)
#check fun (p : f.Rules) (ε : ℝ≥0∞) => (f.joint c p).Knowledge ε
#check fun (ε : ℝ≥0∞) => (Spec.Presentation.view c a f dummy).Private ε

example (q : Request f) (pk : a.Key) (w : Spec.Presentation.Witness a f) :
    (Spec.Presentation.view c a f dummy).valid () (q,pk) w ↔
      Claim f a q pk w.1 w.2.1 w.2.2 := Iff.rfl
end

section
variable {L R : Game} {B : Binding} (d : Routes L R B) {p n : Nat}
    (F γ ε σ α η β μ ν : ℝ≥0∞) (s : ℕ)

#check fun (ρ : Fin n → Fin p) (a : Assembly p) (e t : Fin p → ℝ≥0∞) =>
  Composition ρ a α σ e t β s
#check fun (x : Exchange p) => ReplaceCore x d F γ ε σ μ ν α η β s
#check fun (e : Extension) => AddPredicate e d F γ ε σ α η β s
#check fun (e : Extension) (h : Projection e.previous e.finalView) =>
  ReplacePredicate e h d F γ ε σ α η β s
#check fun (x y : View) (h : Projection x y) (r : Retention) =>
  RemovePredicate x y h r F ε α s
#check fun (a : Issuance) (r : a.Reader) => a.Logged ε s r
#check d.Issued α η β s
end

example (p : Native.Ports 2) :
    p.Qualified ↔ ∀ i s a b, p.compatible i s a b → p.valid i s (p.read i s a b) := Iff.rfl

example (p : Native.Ports 2) {Q A : Type} (j : Native.Joint p Q A) :
    j.Qualified p ↔ ∀ q a, j.evidence q a → ∀ i, p.valid i (j.view q i) (j.read q a i) :=
  Iff.rfl

run_meta do
  let env ← getEnv
  for m in env.header.moduleNames do
    for root in [`Proofs,`Applications,`Bridges,`DeviceBinding,`Socket,`Star,`StarSharp,`Agm,
        `Pseudonym,`Paper,`Verify,`Holders,`Attribution,`Verification,`RunAudit] do
      if root.isPrefixOf m then throwError "Unexpected module {m}"
  logInfo "PASS isolated provider, family, presentation, five edits and native qualification"

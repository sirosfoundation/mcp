import Spec.Foundations.Games

/-!
Both projections are scored on the same submitted packet. No selection of
a successful retry is implicit. The installation supplier must justify the
comparison and all four score identities. The data do not carry those proofs.
-/
namespace Spec
open OracleComp OracleSpec ENNReal

structure Comparison where
  Original : Type
  Left : Type
  Right : Type
  Answer : Type
  Report : Type
  combine : Original → Left → Right → Answer
  detect : Original → Left → Right → Report
  miss : Original → Answer → Prop
  leftBad : Original → Left → Prop
  rightBad : Original → Right → Prop
  wins : Original → Report → Prop

def Comparison.Sound (c : Comparison) : Prop :=
  ∀ o l r, c.miss o (c.combine o l r) →
    c.leftBad o l ∨ c.rightBad o r ∨ c.wins o (c.detect o l r)

/-- L can be a new credential system or a retained system with openings.
R can be a certified family or one new predicate. -/
structure Installation (L R J : Game) (B : Binding) where
  cmp : Comparison
  LSeed : Type → Type
  RSeed : Type → Type
  left : ∀ T, J.Client T → L.Client (LSeed T)
  right : ∀ T, J.Client T → R.Client (RSeed T)
  read : ∀ T, J.Client T → L.Reader (LSeed T) → R.Reader (RSeed T) → J.Reader T
  report : ∀ T, J.Client T → L.Reader (LSeed T) → R.Reader (RSeed T) → B.Client
  sample : ∀ T, J.Client T → L.Reader (LSeed T) → R.Reader (RSeed T) →
    ProbComp (cmp.Original × cmp.Left × cmp.Right)

namespace Installation
variable {L R J : Game} {B : Binding} (i : Installation L R J B)

/-- Eligibility is needed for every admissible pair of local readers. -/
def Closed {T} (p : J.Client T) : Prop :=
  L.eligible _ (i.left T p) ∧ R.eligible _ (i.right T p) ∧
  (∀ l r, L.allowed _ (i.left T p) l → R.allowed _ (i.right T p) r →
    B.allowed (i.report T p l r)) ∧
  (∀ l r, L.allowed _ (i.left T p) l → R.allowed _ (i.right T p) r →
    J.allowed T p (i.read T p l r))

def Aligned : Prop :=
  ∀ T (p : J.Client T) l r,
    let μ := i.sample T p l r
    let c := i.cmp
    L.loss _ (i.left T p) l = Pr{let z ← μ}[c.leftBad z.1 z.2.1] ∧
    R.loss _ (i.right T p) r = Pr{let z ← μ}[c.rightBad z.1 z.2.2] ∧
    B.advantage (i.report T p l r) =
      Pr{let z ← μ}[c.wins z.1 (c.detect z.1 z.2.1 z.2.2)] ∧
    J.loss T p (i.read T p l r) =
      Pr{let z ← μ}[c.miss z.1 (c.combine z.1 z.2.1 z.2.2)]

/-- Given a fixed retained game R, replace L without any hypothesis about the
previous L. Eligibility applies to this installation and this specific client. -/
def RecoverAt {T} (p : J.Client T) (α η β : ℝ≥0∞) : Prop :=
  i.Closed p → L.Knowledge α → R.Knowledge η → B.Secure β →
    J.Returns p (α + (η + β))

def Recover (α η β : ℝ≥0∞) : Prop :=
  ∀ T (p : J.Client T), J.eligible T p → i.RecoverAt p α η β

end Installation
end Spec

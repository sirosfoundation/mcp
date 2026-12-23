import CredProofs.Model.Admission

/-! §IV.E and App. B.B. A block can stand for one occurrence or an
    already jointly qualified subsuite. Each projection has an explicit
    tape, statement map and a left inverse for reassembling the public coins. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Model
open Primitives
namespace Selection

/-- App. B.B, one occurrence has its own challenge. The remaining public
    coordinates must travel on the projected prover's private tape. -/
structure Projection (whole part : Challenge) where
  Other : Type
  draw : Law Other
  split : whole.Public → part.Public × Other
  merge : part.Public × Other → whole.Public
  select : whole.Public → whole.Output → part.Output

namespace Projection
variable {g h : Challenge} (p : Projection g h)

/-- App. B.B, the public splitting law, including the actual commitment parameter. -/
def faithful : Prop :=
  sameLaw (p.split <$> g.draw) (do return (← h.draw, ← p.draw)) ∧
  ∀ x, possible g.draw x → p.merge (p.split x) = x

/-- App. B.B, install the sampled parameter and keep the original tape. -/
def writer {T : Type} (w : g.Writer T) : h.Writer (p.Other × T) :=
  fun x t => let u := p.merge (x,t.1)
             p.select u (w u t.2)

/-- App. B.B, independent draws for residual public setup and the original prover. -/
def tape {T : Type} (t : Law T) : Law (p.Other × T) := do return (← p.draw,← t)

/-- App. B.B, the reader gets its own prover's actual tape. -/
def read {T : Type} (e : h.Reader (p.Other × T)) (x : g.Public) (t : T) :=
  e (p.split x).1 ((p.split x).2,t)

end Projection

/-- §IV.E, one final suite formed from p individually or jointly qualified blocks. -/
structure Blocks (g : Challenge) (p : Nat) where
  part : Fin p → Challenge
  project : (i : Fin p) → Projection g (part i)
  assemble : ((i : Fin p) → Option (part i).Witness) → Option g.Witness

namespace Blocks
variable {g : Challenge} {p : Nat} (b : Blocks g p)

/-- §IV.E and App. B.B, deterministic acceptance and relation conditions only. -/
def wired : Prop :=
  (∀ i, (b.project i).faithful) ∧
  ∀ x, possible g.draw x → ∀ y, g.accepts x y →
    (∀ i, (b.part i).accepts ((b.project i).split x).1 ((b.project i).select x y)) ∧
    ∀ outs, (∀ i, succeeds ((b.part i).valid ((b.project i).split x).1
      ((b.project i).select x y)) (outs i)) →
      succeeds (g.valid x y) (b.assemble outs)

/-- App. B.B, all readers are chosen before the public setup. -/
abbrev Readers (T : Type) := (i : Fin p) → (b.part i).Reader ((b.project i).Other × T)

/-- App. B.B, evaluate every reader at the same original draw and tape. -/
def joint {T : Type} (e : b.Readers T) : g.Reader T :=
  fun x t => b.assemble <$> independent p (fun i => (b.project i).read (e i) x t)

/-- App. B.B, class closure for all admitted writers and every eligible reader tuple. -/
def closes (full : g.Rules) (localRules : (i : Fin p) → (b.part i).Rules) : Prop :=
  ∀ (T : Type) (t : Law T) (w : g.Writer T), full.writer T t w →
    (∀ i, (localRules i).writer _ ((b.project i).tape t) ((b.project i).writer w)) ∧
    ∀ e : b.Readers T,
      (∀ i, (localRules i).reader _ ((b.project i).tape t) ((b.project i).writer w) (e i)) →
      full.reader T t w (b.joint e)

/-- App. B.B, one local qualification per selected occurrence, never for unselected rules. -/
def qualifies (full : g.Rules) (δ : Fin p → Cost) : Prop :=
  b.wired ∧ ∃ q : (i : Fin p) → (b.part i).Rules, b.closes full q ∧
    ∀ i, (b.part i).Knowledge (q i) (δ i)

end Blocks
end Selection
end CredProofs.Model

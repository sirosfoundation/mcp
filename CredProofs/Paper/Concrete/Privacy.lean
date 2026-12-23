import CredProofs.Schemes.Comparison
import CredProofs.Schemes.Supply

/-! §VII.A and App. E. The two retained profiles are parameterized by
    their retained data. For DATE alone R is Unit. For overlap it includes
    the pseudonym response and the full reply word. App. D (recovery), annexes/recovery.tex. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Paper.Privacy
open Schemes Model Primitives

/-- §VII.A, eq:tagged-reuse. Only the source simulator uses the BBS pair.
    The public PS reconstruction includes verification on the prior table. -/
def call : Prop :=
  ∀ {A W G D R Digest B : Type} {o : Oracle A W} (h : History o)
    (b : Schemes.Transfer h G D R Digest) (r : Nat) (g : h.Public) (w : h.Credential)
    (q : h.Request) (t : Table A W) (s : Source B (Option (Visible.Atom G D R W))),
    0 < r → b.scope → Held.cover t (fun a => ∃ d, b.canAsk g q d a) (b.prior g q t) →
    s.supports (b.model g q) → s.error + s.missing ≤ ((2 : Cost)^250)⁻¹ →
    b.consistentDraw r g w q t s.retained →
    distance (h.showReal g w q t) (b.simulation g q t) ≤ heldFee r (b.prior g q t).card

/-- §VII.A, eq:held-reuse. Sample the issuance once and integrate over
    the requests and tables of the real history. -/
def held : Prop :=
  ∀ {A W G D R Digest B : Type} {o : Oracle A W} (h : History o)
    (b : Schemes.Transfer h G D R Digest) (r : Nat) (joint : Law (h.Public × h.Credential))
    (src : h.Public → h.Credential → h.Request → Source B (Option (Visible.Atom G D R W))),
    0 < r → b.hypotheses r joint src →
    distance (h.real joint) (h.simulated b.simulation (Prod.fst <$> joint)) ≤
      Held.exposure h joint r b.prior

/-- App. E.B, S12. A direct fixed-input comparison can be averaged when the
    same cover works for all draws. Projection to public outputs is arbitrary. -/
def direct : Prop :=
  ∀ {K T X Y : Type} (keys : Law K) (draw : K → Law T) (hit : K → T → Prop)
    (real sim : K → T → Law X) (observe : K → X → Law Y) (m r : Nat),
    0 < r →
    (∀ k, possible keys k → contactOnly (draw k) (hit k) (real k) (sim k)) →
    (∀ k, possible keys k → probability (draw k) (hit k) ≤ (m : Cost) / r) →
    distance (keys >>= fun k => (draw k >>= real k) >>= observe k)
      (keys >>= fun k => (draw k >>= sim k) >>= observe k) ≤ (m : Cost) / r

/-- App. E.B, S13. Compare both marked laws through a common reconstruction
    of the two retained predicate distributions. Keep actual refusals. -/
def twoReal : Prop :=
  ∀ {A W B Z P : Type} (s : Source B Z) (q : Law Z) (t : Table A W)
    (keys : P → List A) (left right : Law (Option P × Table A W))
    (k : Z → Law (Option (Option P × Table A W))) (m r : Nat),
    0 < r → s.supports q → s.error + s.missing ≤ ((2 : Cost)^250)⁻¹ →
    sameLaw (mark t keys <$> left) (s.retained >>= k) →
    sameLaw (mark t keys <$> right) (q >>= k) →
    probability left (fun z => mark t keys z = none) ≤ (m : Cost)/r →
    distance left right ≤ heldFee r m

/-- §VII.C, App. D.E and App. E.C. Each occupied tagged cell fixes one of two
    uniform opening coordinates. The list and the pin map are fixed
    before the empty draw. The conditional kernel accounts for any real
    randomness left after sampling that attempt. -/
def onePass : Prop :=
  ∀ {A B W F T P : Type} [DecidableEq A] [DecidableEq B] [Fintype F]
    (field : Law F) (table : Table (B ⊕ A) W) (old : List (B ⊕ A))
    (pin : B ⊕ A → Fin 2 × F) (enabled : (Fin 2 → F) → Bool)
    (first : (Fin 2 → F) → Law (T × (Fin 3 → A × W)))
    (last : (Fin 2 → F) → T → Law (Option ((B × W) × P)))
    (real : OnePass.Attempt (B ⊕ A) W P →
      Law ((Option P × Option Bool) × Table (B ⊕ A) W × Table (B ⊕ A) W)),
    uniform field → 0 < Fintype.card F → Oracle.consistent table →
    (∀ a, (table a).isSome → a ∈ old) →
    (∀ a ∈ old, ∀ ρ z, possible (OnePass.emptyDraw (pure ρ) enabled first last) z →
      OnePass.asks z a → ρ (pin a).1 = (pin a).2) →
    (∀ z, ¬ OnePass.contact table z → sameLaw (real z) (OnePass.simulate (pure z) table)) →
    let draws := independent 2 (X := fun _ => F) (fun _ => field)
    let law := OnePass.emptyDraw draws enabled first last
    probability law (OnePass.contact table) ≤ (old.length : Cost) / Fintype.card F ∧
    distance (law >>= real) (OnePass.simulate law table) ≤ (old.length : Cost)/Fintype.card F

/-- App. E.C, S22. Equality of both prefix laws and conditional pseudonym laws
    suffices for the entire fuller record at a common initial cache. -/
def fuller : Prop :=
  ∀ {A B W P Q F N X : Type} (t : Table B W) (name : N)
    (pack : N → P → Q → Table A W → Table B W → X) (judge : X → Bool)
    (a b : Law (F × Option P × Table A W))
    (x y : F → Law (Option Q × Table B W)),
    sameLaw a b →
    (∀ z, possible a z → z.2.1.isSome → sameLaw (x z.1) (y z.1)) →
    sameLaw (FullReport.report name pack judge <$> FullReport.display t a x)
      (FullReport.report name pack judge <$> FullReport.display t b y)

end CredProofs.Paper.Privacy

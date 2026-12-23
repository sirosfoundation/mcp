import CredProofs.Schemes.Comparison

/-! §VII.B and Appendix D. The two retained profiles are parameterized by
    their retained data. For DATE alone R is Unit. For overlap it includes
    the pseudonym response and the full reply word. -/
namespace CredProofs.Paper.Privacy
open Schemes Model Primitives

/-- §VII.B, eq:tagged-reuse. Only the source simulator uses the BBS pair.
    The public PS reconstruction includes verification on the prior table. -/
def call : Prop :=
  ∀ {A W G D R Digest B : Type} {o : Oracle A W} (h : History o)
    (b : Schemes.Transfer h G D R Digest) (r : Nat) (g : h.Public) (w : h.Credential)
    (q : h.Request) (t : Table A W) (s : Source B (Option (Visible.Atom G D R W))),
    0 < r → b.scope → Held.cover t (fun a => ∃ d, b.canAsk g q d a) (b.prior g q t) →
    s.supports (b.model g q) → s.error + s.missing ≤ ((2 : Cost)^250)⁻¹ →
    b.consistentDraw r g w q t s.retained →
    distance (h.showReal g w q t) (b.simulation g q t) ≤ heldFee r (b.prior g q t).card

/-- §VII.B, eq:held-reuse. Sample the issuance once and integrate over
    the requests and tables of the real history. -/
def held : Prop :=
  ∀ {A W G D R Digest B : Type} {o : Oracle A W} (h : History o)
    (b : Schemes.Transfer h G D R Digest) (r : Nat) (joint : Law (h.Public × h.Credential))
    (src : h.Public → h.Credential → h.Request → Source B (Option (Visible.Atom G D R W))),
    0 < r → b.hypotheses r joint src →
    distance (h.real joint) (h.simulated b.simulation (Prod.fst <$> joint)) ≤
      Held.exposure h joint r b.prior

/-- §D.B, S12. A direct fixed-input comparison can be averaged when the
    same cover works for all draws. Projection to public outputs is arbitrary. -/
def direct : Prop :=
  ∀ {K T X Y : Type} (keys : Law K) (draw : K → Law T) (hit : K → T → Prop)
    (real sim : K → T → Law X) (observe : K → X → Law Y) (m r : Nat),
    0 < r →
    (∀ k, possible keys k → contactOnly (draw k) (hit k) (real k) (sim k)) →
    (∀ k, possible keys k → probability (draw k) (hit k) ≤ (m : Cost) / r) →
    distance (keys >>= fun k => (draw k >>= real k) >>= observe k)
      (keys >>= fun k => (draw k >>= sim k) >>= observe k) ≤ (m : Cost) / r

/-- §D.B, S13. Compare both marked laws through a common reconstruction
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

/-- §C.E and §D.C, S18. Reconstruct once on the persistent table.
    The simulation and real continuation agree off prior contact. -/
def onePass : Prop :=
  ∀ {A W T P : Type} [DecidableEq A] (p : Law T)
    (table : Table A W) (draw : Law (OnePass.Attempt A W P))
    (real ideal : T → Law ((Option P × Option Bool) × Table A W × Table A W))
    (hit : T → Prop) (m r : Nat),
    0 < r → Oracle.consistent table →
    sameLaw (p >>= ideal) (OnePass.simulate draw table) →
    contactOnly p hit real ideal → probability p hit ≤ (m : Cost)/r →
    distance (p >>= real) (OnePass.simulate draw table) ≤ (m : Cost)/r

/-- §D.C, S22. Equality of both prefix laws and conditional pseudonym laws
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

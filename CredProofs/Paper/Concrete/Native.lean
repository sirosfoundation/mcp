import CredProofs.Schemes.Attempts
import CredProofs.Schemes.Residuals
import CredProofs.Schemes.HonestCores
import CredProofs.Schemes.Layouts

/-! §VII and App. C. Native reader implications and honest execution.
    The same m is used by the sign, wallet, and success predicates.
    Profile-specific tape decompositions are separate obligations. App. C (cores), annexes/cores.tex. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Paper.Native
open Schemes

/-- App. C.A, the accepted range pair yields an interval opening or a
    tested nontrivial relation on the same point. -/
def date : Prop :=
  ∀ {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]
    {n : Nat} (lo hi : Nat) (point g h : G) (a b : Date.Transcript F G n),
    Date.compatible lo hi point g h a b →
    Date.explains g h point lo hi (Date.read lo hi a b)

/-- App. C.A–C, the local pseudonym reader returns ordered coefficient
    openings and the original public polynomial value. -/
def pm : Prop :=
  ∀ {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (g h scope : G) (z : F) (C : Fin 2 → G) (nym : G) (a b : F × Pseudonym.Open F),
    Pseudonym.first g h scope z C nym a = Pseudonym.first g h scope z C nym b →
    a.1 ≠ b.1 → Pseudonym.image g h scope z (Pseudonym.recover a b) = (C,nym)

/-- App. C.A–B, the honest DATE program works with each installation's
    own reply. Its reconstructed query does not depend on that reply.
    The final weight must remain invertible in the scalar field. -/
def dateAccepted : Prop :=
  ∀ {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : Nat}
    {W : Type} (decode : W → F) (w : W) (lo hi m : Nat) (g h : G)
    (ρ : F) (u : Fin n → F) (mask : Date.Responses F n),
    lo < hi → hi < 2^32 → lo ≤ m → m ≤ hi → n+1 = Nat.size (hi-lo) →
    (Date.weights n (hi-lo) (Fin.last n) : F) ≠ 0 →
    let play := Date.make g h lo hi m ρ u mask
    Date.accepts lo hi ((m : F) • g + ρ • h) g decode w (play (decode w)) ∧
    Date.first g h (play (decode w)) = Date.first g h (play 0)

/-- App. C.A, successful native DATE presentations on a common opening,
    digest, nonce and tape. Distinct tagged addresses reconstruct from the
    final transcripts. The native views agree on equal decoded replies. -/
def dateView : Prop :=
  ∀ {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {n : Nat} {C D N W T : Type} (ctx : C) (d : D) (nonce : N)
    (lo hi m : Nat) (g h : G) (ρ : F) (u : Fin n → F) (mask : Date.Responses F n)
    (decode : W → F) (w v : W) (left right : T),
    left ≠ right → lo < hi → hi < 2^32 → lo ≤ m → m ≤ hi →
    n+1 = Nat.size (hi-lo) → (Date.weights n (hi-lo) (Fin.last n) : F) ≠ 0 →
    let point := (m : F) • g + ρ • h
    let play := Date.make g h lo hi m ρ u mask
    let payload := fun c => Date.payload ctx d nonce lo hi point g h (play c)
    let ask₁ := (left,payload 0)
    let ask₂ := (right,payload 0)
    ask₁ ≠ ask₂ ∧ ask₁ = (left,payload (decode w)) ∧ ask₂ = (right,payload (decode v)) ∧
    Date.accepts lo hi point g decode w (play (decode w)) ∧
    Date.accepts lo hi point g decode v (play (decode v)) ∧
    (decode w = decode v →
      (payload (decode w),play (decode w)) = (payload (decode v),play (decode v)))

/-- §VII.A and App. D.B, both actual readers use the original commitments.
    At a shared slot the openings agree or their difference is a tested
    nonzero relation. A DATE exception remains a separate alternative. -/
def joint : Prop :=
  ∀ {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]
    {n k : Nat} (l : Schemes.Layout k 2) (C : Fin k → G)
    (lo hi : Nat) (g h scope : G) (z : F) (nym : G) (a b : Date.Transcript F G n)
    (p q : F × Pseudonym.Open F),
    Date.compatible lo hi (C l.date) g h a b →
    Pseudonym.first g h scope z (C ∘ l.coefficients) nym p =
      Pseudonym.first g h scope z (C ∘ l.coefficients) nym q →
    p.1 ≠ q.1 →
    let (D,P) := Pseudonym.project C l.date l.coefficients
    let (d,v) := Pseudonym.both lo hi a b p q
    Date.explains g h D lo hi d ∧ Pseudonym.image g h scope z v = (P,nym) ∧
    ∀ m r, d = .inl (m,r) →
      Pseudonym.shared l.date l.coefficients ((m : F),r) v ∨
      ∃ i, l.coefficients i = l.date ∧
        ∃ e, Date.compareOpening (v i) d = some e ∧ e ≠ 0 ∧ e.1 • g + e.2 • h = 0

/-- App. C.B–C, PS has no signing stop and tests the ordinary pseudonym
    mask exactly once if present. A point nonce gives the support case. -/
def psGuardRate : Prop :=
  ∀ {F : Type} [Fintype F] (draw : Law F) (s : Showing) (m : Fin 6 → Nat)
    (nonce : Law s.N) (pm : Bool) (bad : Fin pm.toNat → F)
    (play : (Fin pm.toNat → F) → Law s.Observation),
    1 < Fintype.card F → uniform draw → s.guards m nonce draw bad play →
    probability (s.run m nonce) (Wallet.success m s.valid) =
      (1 - (Fintype.card F : Cost)⁻¹)^pm.toNat ∧
    ∃ z, possible (s.run m nonce) z ∧ Wallet.success m s.valid z

/-- App. C.B–C, one forbidden exponent, one holder shift, n commitments
    and, when present, one ordinary mask. The two widths give exponents
    four and six. No retry or conditioning on signing success. -/
def sharpGuardRate : Prop :=
  ∀ {F : Type} [Fintype F] (draw : Law F) (s : Showing) (m : Fin 6 → Nat)
    (nonce : Law s.N) (pm : Bool) (n : Nat) (bad : Fin (n+2+pm.toNat) → F)
    (play : (Fin (n+2+pm.toNat) → F) → Law s.Observation),
    1 < Fintype.card F → uniform draw → s.guards m nonce draw bad play →
    probability (s.run m nonce) (Wallet.success m s.valid) =
      keyedRate (Fintype.card F) n pm ∧
    ∃ z, possible (s.run m nonce) z ∧ Wallet.success m s.valid z

/-- App. C.B–C, unconditioned failure includes refusal and all prover stops. -/
def bbsGuardRate : Prop :=
  ∀ (s : Showing) (m : Fin 6 → Nat) (nonce : Law s.N) (pm : Bool)
    {T : Type} (audit : Law T) (out : T → s.Observation)
    (bad : Fin (16 + 3*pm.toNat) → T → Prop) (wide : T → Prop),
    s.bbsGuards m nonce pm audit out bad wide →
    probability (s.run m nonce) (fun z => ¬ Wallet.success m s.valid z) ≤
      ((2 : Cost)^250)⁻¹ ∧ ∃ z, possible (s.run m nonce) z ∧ Wallet.success m s.valid z

open Honest

/-- App. C.B–C, support and singleton-log success for PS. All mask draws,
    the real signature and all verifier equations are inside ps. -/
def psRate : Prop :=
  ∀ {F G H T N D : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
    [AddCommGroup T] [Module F T] {pm : Bool}
    (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)
    (e : G → H → T) (base : G) (bp : H) (key : Fˣ × (Fin 6 → Fˣ)),
    1 < Fintype.card F → u.eligible m → uniform d.field → uniform d.units →
    base ≠ 0 → bp ≠ 0 → bilinear (F := F) e →
    let run := Honest.ps u d m e base bp key
    probability run (success m) = (1 - (Fintype.card F : Cost)⁻¹)^pm.toNat ∧
    ∃ z, possible run z ∧ success m z

/-- App. C.B, ready keyed holder, arbitrary commitment width, before
    issuance risk or the optional pseudonym mask is included. -/
def preparedRate : Prop :=
  ∀ {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G]
    {n : Nat} (field : Law F) (H g h : G) (v : Fˣ) (m : Fin n → F),
    1 < Fintype.card F → uniform field → H ≠ 0 → h ≠ 0 →
    (∀ y : G, ∃ a : F, a • h = y) →
    probability (prepared field H g h v m) id =
      (1 - (Fintype.card F : Cost)⁻¹)^(n+1)

/-- App. C.B–C, actual keyed signing draw and the distinct holder and
    validity challenges, with no conditioning on success. -/
def sharpRate : Prop :=
  ∀ {F G N D : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [DecidableEq G] [Module F G] {pm : Bool}
    (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)
    (I H B : G) (Y : Fin 6 → G) (x v : Fˣ),
    1 < Fintype.card F → u.eligible m → uniform d.field → uniform d.units →
    Relations.sharpBases I H → I ≠ 0 → H ≠ 0 →
    Keyed.numerator B Y (v.val • H) (encode F m) ≠ 0 →
    let run := Honest.keyed u d m I H B Y x v
    probability run (success m) = keyedRate (Fintype.card F) (width pm) pm ∧
    ∃ z, possible run z ∧ success m z

/-- App. C.B–C, the field-size expression and its BLS specialization. No
    guard oracle or caller-supplied distribution over accepting tapes. -/
def bbsRate : Prop :=
  ∀ {F G H T N D : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [DecidableEq G] [Module F G] [AddCommGroup H] [Module F H]
    [AddCommGroup T] [Module F T] {pm : Bool}
    (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)
    (e : G → H → T) (bp : H) (key : Fˣ) (P Q : G) (Y : Fin 6 → G) (dom : F),
    1 < Fintype.card F → CharP F (Fintype.card F) → Fintype.card F ≤ 2^192 * 2^192 → u.eligible m →
    uniform d.field → uniform d.units → bp ≠ 0 → bilinear (F := F) e →
    Relations.messageBase P Q Y dom (encode F m) ≠ 0 →
    let run := Honest.bbs u d m e bp key P Q Y dom
    let failure := probability run (fun z => ¬ success m z)
    failure ≤ (18 + 3*(pm.toNat : Cost)) / Fintype.card F ∧
    (Fintype.card F = scalarOrder →
      failure ≤ ((2 : Cost)^250)⁻¹ ∧ ∃ z, possible run z ∧ success m z)

/-- §VII.A, changing the date need not change the scoped pseudonym.
    Both records must meet the independently supplied eligibility rule. -/
def matched : Prop :=
  ∀ {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (ok : (Fin 6 → F) → Prop) (z date : F) (scope : G) (m : Fin 6 → F),
    ok m → ok (Pseudonym.change z date m) → date ≠ m 1 →
    let u := Pseudonym.change z date m
    u 1 = date ∧ m ≠ u ∧ Pseudonym.matched ok z scope m u

/-- §VII.C, App. D.C, the two distinct challenge pairs on one honest
    preparation give the same tag, holder scalar, vector and blindings.
    This checks the honest branch of the reader only. -/
def keyedReturn : Prop :=
  ∀ {F G W : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (B H g b : G) (Y : Fin 6 → G) (tag : G) (e h : F) (m : Fin 6 → F)
    (i j : Fˣ) (shift : F) (ρ : Fin 2 → F) (s : F) (mask : Readers.Secrets F 6 2)
    (decode : W → F) (a a' c c' : W),
    Readers.compatible decode a a' → Readers.compatible decode c c' →
    let A := (Keyed.points B H g b Y tag e h m i j shift ρ).1
    let play := Keyed.transcripts m e h i j shift ρ s mask
    let u := play (decode a) (decode c)
    let v := play (decode a') (decode c')
    Readers.readCore A u.1 v.1 u.2 v.2 = .inl (tag,e,h,m,ρ)

/-- §VII.C, App. D.E, a valid recovered tag not winning the pair test
    has a *single* successful row. Raw equality needs faithful encoding
    on both sides. A difference otherwise witnesses a collision. -/
def loggedHolder : Prop :=
  ∀ {F G R : Type} [Field F] [AddCommGroup G] [Module F G]
    (U H B g b : G) (Y : Fin 6 → G) (x : F) (z : Residuals.Returned F G)
    (v : Residuals.Candidate F G) (enc : R → F) (ok : R → Prop)
    (log : List (G × (Fin 6 → R))) (m : Fin 6 → R),
    z.core = some (.inl v) → v.tag ≠ 0 → x + v.exponent ≠ 0 →
    (x + v.exponent) • v.tag = Keyed.numerator B Y (v.holder • H) v.values →
    v.values = Relations.ordered enc id m →
    (∀ i, ok (m i)) → (∀ r ∈ log, ∀ i, ok (r.2 i)) →
    ¬ Residuals.tests U H (x • U) B Y g b x
      (log.map (fun r => (r.1, Relations.ordered enc id r.2))) z 0 →
    let rows := log.map (fun r => (r.1, Relations.ordered enc id r.2))
    Keyed.sameSubject H rows v.holder v.values ∧
    ((faithful ok enc → sameRow log (v.holder • H) m) ∧
      (sameRow log (v.holder • H) m ∨
        ∃ r ∈ log, r.1 = v.holder • H ∧ ∃ i, Readers.collision enc (m i) (r.2 i)))

/-- App. D.C, four keyed collection reads followed by the verifier reads.
    This is exact word equality, including on an already occupied table. -/
def collection : Prop :=
  ∀ {A W : Type} (o : Primitives.Oracle A W) (t : Primitives.Table A W)
    (pm h v d : A),
    Primitives.Oracle.consistent t →
    ∀ z, possible (Readers.readTwice o t pm h v d) z →
      z.1.length = 4 ∧ z.1 = z.2.1 ∧ Primitives.Oracle.extendsTable t z.2.2 ∧
      ∀ a ∈ Readers.allKeys pm h v d, (z.2.2 a).isSome

end CredProofs.Paper.Native

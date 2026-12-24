import CredProofs.Security.Concrete.FullRate
import CredProofs.Security.Concrete.FullScore
import CredProofs.Applied.Held

/-! App. E.C. Compare both unfiltered records on common prior tables. The public simulation instead uses fresh addresses and the always-true decision on released packets. -/
namespace CredProofs.Applied.FullKeyed
open OracleComp ENNReal Schemes Primitives

open Security Security.Concrete
open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
  (t : Cache G N D)
local notation "pk₀" => k.val • s.U
local notation "nym₀" => Pseudonym.nym s.z s.scope m
variable (u : Last G N D)
open Concrete.FullFirst
local notation "run₃" => FullFirst.program s k m secret sig n t
local notation "see₃" => FullFirst.read s k m secret sig n t
local notation "part₃" => response s k m secret sig n

open Concrete.FullJoin
local notation "show₄" => display s k m secret sig n t u

open Concrete.SharpSample (Ready)
variable [DecidableEq G]
local notation "real" => observation s k m secret sig n t u

def simulator (issuer : G) (d : Fr) (y : G) (n : N) (t : Cache G N D) (u : Last G N D) :=
  FullReport.report y (pack s) (fun _ => true) <$>
    FullReport.display u (FullFirst.simulator s issuer d y n t)
      (fun f => FullLast.simulator s u f.1 y)

theorem two (w : Vector6) (other : Fr) (tag : G × Fr)
    (ok : Ready s k m secret sig) (ok' : Ready s k w other tag)
    (d : m 0 = w 0) (ny : nym₀ = Pseudonym.nym s.z s.scope w) :
    real =ᵈ observation s k w other tag n t u := by
  refine ((common s k m secret sig n t u).map _).trans (EvalDistEq.trans ?_
    ((common s k w other tag n t u).map _).symm)
  rw [ny]
  exact Applied.Held.fuller u _ _ _ _ _ _ _ (FirstLaw.two s k m secret sig n t w other tag
    ok ok' d ny) (fun _ _ _ => EvalDistEq.rfl)

theorem public_exact (ok : Ready s k m secret sig)
    (clear : FirstLaw.Clear s k m secret sig n t) (free : LastLaw.Clear u nym₀) :
    real =ᵈ simulator s pk₀ (m 0) nym₀ n t u := by
  have eq : real = FullReport.report nym₀ (pack s) (fun _ => true) <$> show₄ := by
    rw [observation,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support
    exact fun z hz => congrArg pure (FullScore.honest s k m secret sig n t u ok z hz)
  rw [eq]
  let K := fun f : Front3 G N D => FullLast.simulator s u f.1 nym₀
  refine ((FullJoin.append s k m secret sig n t u K
    (fun f a good => LastLaw.fresh s u f.1 nym₀ a good free)).map _).trans ?_
  exact Applied.Held.fuller u _ _ _ _ _ _ _ (FirstLaw.fresh s k m secret sig n t ok clear)
    (fun _ _ _ => EvalDistEq.rfl)

theorem acceptance (v : Frˣ) (ok : Ready s k m v.val sig) (hn : s.H ≠ 0) (hh : s.h ≠ 0) :
    probability (observation s k m v.val sig n t u) (fun z => z.2.2.2 = some true) =
      (1 - (scalarOrder : Cost)⁻¹)^4 := by
  rw [observation,probability,prEvent_map]
  refine Eq.trans ?_ (FullRate.release s k m sig n t u v hn hh ok.ok.2.2.1 ok.cyc)
  apply Lemmas.Probability.Rate.pointwise
  intro z hz
  rw [FullScore.honest s k m v.val sig n t u ok z hz]
  rcases z with ⟨f,⟨_|p,t'⟩,⟨_|r,u'⟩⟩ <;> simp [FullReport.report,FullRate.released]
end

end CredProofs.Applied.FullKeyed

/-! App. E.C. For a held credential there is no issuance draw. Any number
of commitments can be followed by the ordinary two-coefficient mask. A
report can retain tables and failures. Its pointwise check must reject a
failed preparation, and on a good preparation must agree with the mask
test on every supported continuation. -/
namespace CredProofs.Applied.KeyedWidth
open OracleComp ENNReal Schemes Primitives
open Schemes.Honest Lemmas.Probability.Rate Lemmas.Probability.Events
noncomputable section

variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G]
    {n : Nat} (field : Law F) (H g h : G) (v : Fˣ) (m : Fin n → F)
    {T R : Type} (p : Law T) (gate : T → Prop)
local notation "a₀" => (1 - (Fintype.card F : Cost)⁻¹)

/-- Only the preparation flag is projected. The continuation receives
    the original sample, including the actual commitment openings. -/
theorem factor (next : T → Law R) (accept : R → Prop) (q : Cost)
    (big : 1 < Fintype.card F) (uf : uniform field) (hn : H ≠ 0) (nz : h ≠ 0)
    (cyc : ∀ y : G, ∃ d : F, d • h = y)
    (prep : gate <$> p =ᵈ prepared field H g h v m)
    (each : ∀ a, possible p a → probability (next a) accept = fee (gate a) * q) :
    probability (p >>= next) accept = a₀^(n+1) * q := by
  have law := prep.prEvent_eq id
  rw [prEvent_map] at law
  rw [contingent _ _ _ _ _ each]
  exact congrArg (· * q) (law.trans
    (Security.Honest.Prepared.prepared_rate field H g h v m big uf hn nz cyc))

open scoped Classical in
/-- The mask is sampled only after a successful preparation. -/
def run (stop : T → Law R) (send : T → Pseudonym.Open F → Law R) : Law R :=
  p >>= fun a => if gate a then masks field >>= send a else stop a

theorem acceptance (scope : G) (z : F) (stop : T → Law R)
    (send : T → Pseudonym.Open F → Law R) (accept : R → Prop)
    (big : 1 < Fintype.card F) (uf : uniform field) (hn : H ≠ 0) (nz : h ≠ 0)
    (cyc : ∀ y : G, ∃ d : F, d • h = y) (ns : scope ≠ 0)
    (prep : gate <$> p =ᵈ prepared field H g h v m)
    (early : ∀ a, possible p a → ¬gate a → ∀ r, possible (stop a) r → ¬accept r)
    (score : ∀ a, possible p a → gate a → ∀ b, possible (masks field) b →
      ∀ r, possible (send a b) r → (accept r ↔ (Pseudonym.image g h scope z b).2 ≠ 0)) :
    probability (run field p gate stop send) accept = a₀^(n+2) := by
  unfold run
  rw [pow_succ _ (n+1)]
  refine factor field H g h v m p gate _ accept a₀ big uf hn nz cyc prep ?_
  intro a ha
  by_cases ok : gate a
  · rw [ite_eq_left ok,fee_true ok,one_mul]
    exact (decide_at _ _ _ _ (score a ha ok)).trans
      (Security.Honest.Mask.mask g h scope z field uf ns)
  · rw [ite_eq_right ok,fee_false ok,zero_mul]
    exact prEvent_eq_zero_of_forall_mem_support _ _ (early a ha ok)

omit [Fintype F] in
/-- A sufficient way to establish the preparation law. The local sample
    can include private coins. The proof never asks a public observer to
    recover these coins from the visible packet. -/
theorem projection (coins : T → F × (Fin n → F))
    (fresh : coins <$> p =ᵈ (do return (← field,← vector field n)))
    (test : ∀ a, possible p a → (gate a ↔ (v.val+(coins a).1) • H ≠ 0 ∧
      ∀ i, m i • g + (coins a).2 i • h ≠ 0)) :
    gate <$> p =ᵈ prepared field H g h v m := by
  let f (z : F × (Fin n → F)) := (v.val+z.1) • H ≠ 0 ∧ ∀ i, m i • g + z.2 i • h ≠ 0
  have law := fresh.map f
  rw [← comp_map] at law
  have eq : gate <$> p = (f ∘ coins) <$> p := by
    rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support
    exact fun a ha => congrArg pure (propext (test a ha))
  rw [eq]
  simp only [map_bind,map_pure] at law
  exact law

/-- The full reporter includes both tables even when a component refuses.
    The first-stage record may include private data needed to construct the
    second proof. Only the public part need be retained after scoring.
    No freshness condition is imposed on either table. -/
theorem report {A B W P Q Front Name Packet : Type}
    (scope : G) (z : F) (initial : Table B W)
    (first : Law (Front × Option P × Table A W))
    (last : Front → Pseudonym.Open F → Law (Option Q × Table B W))
    (nym : Name) (pack : Name → P → Q → Table A W → Table B W → Packet)
    (verify : Packet → Bool)
    (big : 1 < Fintype.card F) (uf : uniform field) (hn : H ≠ 0) (nz : h ≠ 0)
    (cyc : ∀ y : G, ∃ d : F, d • h = y) (ns : scope ≠ 0)
    (coins : Front × Option P × Table A W → F × (Fin n → F))
    (fresh : coins <$> first =ᵈ (do return (← field,← vector field n)))
    (test : ∀ a, possible first a → (a.2.1.isSome = true ↔ (v.val+(coins a).1) • H ≠ 0 ∧
      ∀ i, m i • g + (coins a).2 i • h ≠ 0))
    (guard : ∀ f a t, possible first (f,some a,t) → ∀ b, possible (masks field) b →
      ∀ r, possible (last f b) r → (r.1.isSome = true ↔ (Pseudonym.image g h scope z b).2 ≠ 0))
    (honest : ∀ f a t d t', possible (FullReport.display initial first
        (fun f => masks field >>= last f)) ⟨f,(some a,t),(some d,t')⟩ →
      verify (pack nym a d t t') = true) :
    probability (FullReport.report nym pack verify <$>
        FullReport.display initial first (fun f => masks field >>= last f))
      (fun r => r.2.2.2 = some true) = a₀^(n+2) := by
  have prep := projection field H g h v m first (fun a => a.2.1.isSome = true) coins fresh test
  let both := fun r : FullReport.Record A B W P Q Front =>
    r.prefixResult.1.isSome = true ∧ r.pmResult.1.isSome = true
  rw [probability,prEvent_map]
  refine Eq.trans (pointwise _ _ both ?_) ?_
  · rintro ⟨f,⟨_|a,t⟩,⟨_|d,t'⟩⟩ hr <;> simp [both,FullReport.report]
    exact honest f a t d t' hr
  unfold FullReport.display
  rw [pow_succ _ (n+1)]
  refine factor field H g h v m first _ _ both a₀ big uf hn nz cyc prep ?_
  rintro ⟨f,⟨_|a,t⟩⟩ hs
  · simp [probability,both,fee]
  · simp only [Option.isSome_some,ite_true,fee_true (P:=True) trivial,one_mul]
    refine Eq.trans ?_ (Security.Honest.Mask.mask g h scope z field uf ns)
    rw [bind_assoc]
    apply decide_at
    intro b hb r hr
    simp only [possible,mem_support_bind_iff,mem_support_pure_iff] at hr
    obtain ⟨q,hq,rfl⟩ := hr
    exact (and_iff_right rfl).trans (guard f a t hs b hb q hq)

/-- A score-only instance with both failure outcomes retained. -/
def masked (scope : G) (z : F) : Law (Option Prop) :=
  run field (prepared field H g h v m) id (fun _ => pure none)
    (fun _ b => pure (some ((Pseudonym.image g h scope z b).2 ≠ 0)))

theorem held (scope : G) (z : F)
    (big : 1 < Fintype.card F) (uf : uniform field) (hn : H ≠ 0) (nz : h ≠ 0)
    (cyc : ∀ y : G, ∃ d : F, d • h = y) (ns : scope ≠ 0) :
    probability (masked field H g h v m scope z) (· = some True) = a₀^(n+2) := by
  unfold masked
  refine acceptance field H g h v m _ id scope z _ _ _ big uf hn nz cyc ns ?_ ?_ ?_
  · rw [id_map]
  · intro _ _ _ r hr
    simp [eq_of_mem_support_pure _ hr]
  · intro _ _ _ _ _ r hr
    simp [eq_of_mem_support_pure _ hr]

/-- A new signing attempt adds one independent factor. The log, issued
    signature, nonce and wallet status have the original trial type. -/
theorem withIssuance [DecidableEq F] [DecidableEq G] {N : Type}
    (B : G) (Y : Fin 6 → G) (x : Fˣ) (raw : Fin 6 → Nat)
    (nonce : Law N) (wallet : G × F → N → Law Status)
    (uf : uniform field) (hn : H ≠ 0)
    (num : Keyed.numerator B Y (v.val • H) (encode F raw) ≠ 0)
    (price : Cost)
    (ready : ∀ sig, possible (Keyed.issue field B Y x.val (v.val • H) (encode F raw))
      (some sig) → ∀ n, probability (wallet sig n) Security.Honest.Predicates.pass = price) :
    probability (attempt raw (Keyed.issue field B Y x.val (v.val • H) (encode F raw))
      nonce wallet) (success raw) = a₀ * price := by
  rw [Security.Honest.Trial.single _ _ _ _ _ ready,Security.Honest.Trial.not_refused,
    Security.Issuer.Refusal.keyed _ _ _ _ _ _ uf x.ne_zero (smul_ne_zero v.ne_zero hn) num]

section
variable [DecidableEq F] [DecidableEq G] {N : Type}
  (B : G) (Y : Fin 6 → G) (x : Fˣ) (raw : Fin 6 → Nat) (nonce : Law N)
  (pos : Fin n → Fin 6)
local notation "sign" => Keyed.issue field B Y x.val (v.val • H) (encode F raw)
local notation "values" => (encode F raw ∘ pos)
local notation "pass" => Security.Honest.Predicates.pass

/-- App. C.B. Charge signing and the range preparation, without a
    pseudonym. The verifier must pass precisely on good preparations. -/
theorem issuedRange (showing : G × F → N → T → Law Status)
    (big : 1 < Fintype.card F) (uf : uniform field) (hn : H ≠ 0) (nz : h ≠ 0)
    (cyc : ∀ y : G, ∃ d : F, d • h = y)
    (num : Keyed.numerator B Y (v.val • H) (encode F raw) ≠ 0)
    (prep : gate <$> p =ᵈ prepared field H g h v values)
    (score : ∀ sig, possible sign (some sig) → ∀ j a, possible p a →
      ∀ r, possible (showing sig j a) r → (pass r ↔ gate a)) :
    probability (attempt raw sign nonce (fun sig j => p >>= showing sig j)) (success raw) =
      a₀^(n+2) := by
  rw [pow_succ' _ (n+1)]
  apply withIssuance field H v B Y x raw nonce _ uf hn num
  intro sig hs j
  have law := prep.prEvent_eq id
  rw [prEvent_map] at law
  exact (decide_at _ _ _ gate (score sig hs j)).trans (law.trans
    (Security.Honest.Prepared.prepared_rate field H g h v values big uf hn nz cyc))

/-- App. C.C. One signing draw and the extra mask both count. -/
theorem issuedWithMask (scope : G) (z : F) (stop : T → Law Status)
    (send : G × F → N → T → Pseudonym.Open F → Law Status)
    (big : 1 < Fintype.card F) (uf : uniform field) (hn : H ≠ 0) (nz : h ≠ 0)
    (cyc : ∀ y : G, ∃ d : F, d • h = y) (ns : scope ≠ 0)
    (num : Keyed.numerator B Y (v.val • H) (encode F raw) ≠ 0)
    (prep : gate <$> p =ᵈ prepared field H g h v values)
    (early : ∀ a, possible p a → ¬gate a → ∀ r, possible (stop a) r → ¬pass r)
    (score : ∀ sig, possible sign (some sig) → ∀ j a, possible p a → gate a →
      ∀ b, possible (masks field) b → ∀ r, possible (send sig j a b) r →
      (pass r ↔ (Pseudonym.image g h scope z b).2 ≠ 0)) :
    probability (attempt raw sign nonce (fun sig j => run field p gate stop (send sig j)))
      (success raw) = a₀^(n+3) := by
  rw [pow_succ' _ (n+2)]
  apply withIssuance field H v B Y x raw nonce _ uf hn num
  intro sig hs j
  exact acceptance field H g h v values p gate scope z stop (send sig j) pass
    big uf hn nz cyc ns prep early (score sig hs j)
end

end
end CredProofs.Applied.KeyedWidth

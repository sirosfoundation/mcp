import CredProofs.Schemes.Attempts

/-! §VII and Appendix B. Native reader implications and honest execution.
    The same m is used by the sign, wallet, and success predicates.
    Profile-specific tape decompositions are separate obligations. -/
namespace CredProofs.Paper.Native
open Schemes

/-- §B.A, the accepted range pair yields an interval opening or a
    tested nontrivial relation on the same point. -/
def date : Prop :=
  ∀ {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]
    {n : Nat} (lo hi : Nat) (point g h : G) (a b : Date.Transcript F G n),
    Date.compatible lo hi point g h a b →
    Date.explains g h point lo hi (Date.read lo hi a b)

/-- §B.A–C, the local pseudonym reader returns ordered coefficient
    openings and the original public polynomial value. -/
def pm : Prop :=
  ∀ {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (g h scope : G) (z : F) (C : Fin 2 → G) (nym : G) (a b : F × Pseudonym.Open F),
    Pseudonym.first g h scope z C nym a = Pseudonym.first g h scope z C nym b →
    a.1 ≠ b.1 → Pseudonym.image g h scope z (Pseudonym.recover a b) = (C,nym)

/-- §B.A–B, the honest DATE program works with each installation's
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

/-- §B.A, the same native range view follows exactly at matched inputs,
    masks and reply. Equality permits unrelated outer credential packets. -/
def dateView : Prop :=
  ∀ {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {n : Nat} {C D N : Type} (ctx : C) (d : D) (nonce : N)
    (lo hi m : Nat) (g h : G) (ρ : F) (u : Fin n → F) (mask : Date.Responses F n)
    (c : F) (a b : Date.Transcript F G n),
    a = Date.make g h lo hi m ρ u mask c → b = Date.make g h lo hi m ρ u mask c →
    let point := (m : F) • g + ρ • h
    (Date.payload ctx d nonce lo hi point g h a,a) =
      (Date.payload ctx d nonce lo hi point g h b,b)

/-- §B.B–C, PS has no signing stop and tests the ordinary pseudonym
    mask exactly once if present. A point nonce gives the support case. -/
def psRate : Prop :=
  ∀ {F : Type} [Fintype F] (draw : Law F) (s : Showing) (m : Fin 6 → Nat)
    (nonce : Law s.N) (pm : Bool) (bad : Fin pm.toNat → F)
    (play : (Fin pm.toNat → F) → Law s.Observation),
    1 < Fintype.card F → uniform draw → s.guards m nonce draw bad play →
    probability (s.run m nonce) (Wallet.success m s.valid) =
      (1 - (Fintype.card F : Cost)⁻¹)^pm.toNat ∧
    ∃ z, possible (s.run m nonce) z ∧ Wallet.success m s.valid z

/-- §B.B–C, one forbidden exponent, one holder shift, n commitments
    and, when present, one ordinary mask. The two widths give exponents
    four and six. No retry or conditioning on signing success. -/
def sharpRate : Prop :=
  ∀ {F : Type} [Fintype F] (draw : Law F) (s : Showing) (m : Fin 6 → Nat)
    (nonce : Law s.N) (pm : Bool) (n : Nat) (bad : Fin (n+2+pm.toNat) → F)
    (play : (Fin (n+2+pm.toNat) → F) → Law s.Observation),
    1 < Fintype.card F → uniform draw → s.guards m nonce draw bad play →
    probability (s.run m nonce) (Wallet.success m s.valid) =
      keyedRate (Fintype.card F) n pm ∧
    ∃ z, possible (s.run m nonce) z ∧ Wallet.success m s.valid z

/-- §B.B–C, unconditioned failure includes refusal and all prover stops. -/
def bbsRate : Prop :=
  ∀ (s : Showing) (m : Fin 6 → Nat) (nonce : Law s.N) (pm : Bool)
    {T : Type} (audit : Law T) (out : T → s.Observation)
    (bad : Fin (16 + 3*pm.toNat) → T → Prop) (wide : T → Prop),
    s.bbsGuards m nonce pm audit out bad wide →
    probability (s.run m nonce) (fun z => ¬ Wallet.success m s.valid z) ≤
      ((2 : Cost)^250)⁻¹ ∧ ∃ z, possible (s.run m nonce) z ∧ Wallet.success m s.valid z

end CredProofs.Paper.Native

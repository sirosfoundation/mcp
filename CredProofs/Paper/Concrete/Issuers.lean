import CredProofs.Schemes.Supply
import CredProofs.Schemes.Transcripts
import CredProofs.Schemes.Roster
import CredProofs.Schemes.Visible

/-! §VII.B–C. Distributional obligations, separate from the provider events. App. C (cores), annexes/cores.tex. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Paper.Issuers
open Schemes

/-- §VII.B, S16. The issuer vector is drawn once. Transport is necessary
    only when changing the key law, and assumes the same conditional program. -/
def changeLaw : Prop :=
  ∀ {F X : Type} [Field F] [Fintype F] [Fintype Fˣ]
    (full : Law F) (unit : Law Fˣ) (run : F × (Fin 6 → F) → Law X),
    uniform full → uniform unit →
    distance (PS.unrestricted full >>= run) (PS.key unit >>= run) ≤
      PS.keyFee (Fintype.card F)

/-- §VII.B, S17. One pre-service sample and an independent pre-switch
    candidate. No independence is asserted of the post-switch report. -/
def auxiliary : Prop :=
  ∀ {F G : Type} [Zero G] (r : Nat) (b : BBS.Auxiliary F G)
    (prior : Law (Option (Fin 6 → F))),
    0 < r → b.eligible r → b.bad prior ≤ 3 / r

/-- App. C.B, S03. For every admitted nonzero numerator, two different
    exponent values cause BBS refusal. -/
def bbsRefusal : Prop :=
  ∀ {F G : Type} [Field F] [Fintype F] [DecidableEq F] [Zero G] [DecidableEq G]
    [SMul F G] (draw : Law F) (B : (Fin 6 → F) → G) (x : F) (m : Fin 6 → F),
    uniform draw → x ≠ 0 → B m ≠ 0 →
    probability (BBS.draw draw B x m) (· = none) = 2 / Fintype.card F

/-- App. C.B–C, S03/S05. The typed keyed signer permits exponent zero.
    The policy, holder check and numerator test precede this call. -/
def keyedRefusal : Prop :=
  ∀ {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
    [DecidableEq G] [Module F G] (draw : Law F) (B : G) (Y : Fin 6 → G)
    (x : F) (P : G) (m : Fin 6 → F),
    uniform draw → x ≠ 0 → P ≠ 0 → Keyed.numerator B Y P m ≠ 0 →
    probability (Keyed.issue draw B Y x P m) (· = none) = (Fintype.card F : Cost)⁻¹

/-- §VII.C, S21. Deny an over-cap disclosure atomically, including the key.
    An empty roster of a registered, undisclosed holder still releases its key. -/
def roster : Prop :=
  ∀ {n : Nat} {H Sig : Type} (a : Roster.Account n H Sig) (credit : Nat) (h : H),
    a.key = some h → a.cached = none →
    let xs := (List.finRange n).filterMap fun i => (a.live i).map (fun r => (i,r))
    (credit < xs.length → Roster.drain a credit = (none,a,credit,[])) ∧
    (xs.length ≤ credit →
      let z := Roster.drain a credit
      z.1 = some (h,xs.reverse) ∧ z.2.2 = (credit-xs.length,xs.map Prod.fst) ∧
      Roster.drain z.2.1 z.2.2.1 = (z.1,z.2.1,z.2.2.1,[]))

/-- §VII.B, App. D, S17. The nonzero generator at the disclosed
    coordinate forces at least one of the two choices to work. At the BLS
    scalar order this supplies the auxiliary premise, separately from any
    switching and replay argument. -/
def sampler : Prop :=
  ∀ {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [DecidableEq G] [Module F G]
    (d : Law F) (P Q : G) (Y : Fin 6 → G) (dom x : F),
    uniform d → x ≠ 0 → Y 0 ≠ 0 →
    (BBS.supply d (Relations.messageBase P Q Y dom) x).eligible (Fintype.card F)

/-- App. D.E, the extra row is private to the signing client. A successful
    response gives the linked pair at the actual public key. The only
    value sent on to the simulator is that pair. -/
def linkedSample : Prop :=
  ∀ {F G K : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
    [DecidableEq G] [Module F G] (d : Law F) (P Q : G) (Y : Fin 6 → G)
    (pk : F → K) (domain : K → Option F) (x : F),
    uniform d → x ≠ 0 → Y 0 ≠ 0 → BBS.totalDomain pk domain →
    ∃ dom, domain (pk x) = some dom ∧
      let a := BBS.supply d (Relations.messageBase P Q Y dom) x
      let run := a.report (fun pair => pure pair)
      a.eligible (Fintype.card F) ∧
      probability run (fun z => z.1 = none) ≤ 2 / Fintype.card F ∧
      ∀ z, possible run z →
        (z = (none,[])) ∨
        ∃ pair m, z = (some pair,[m]) ∧ possible a.vector m ∧
          a.admitted m ∧ Visible.linked x pair

/-- §VII.C, the point is registered before signing. Compare success of the
    actual exponent draw, on this admissible row, with the public coin. -/
def registeredCoin : Prop :=
  ∀ {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
    [DecidableEq G] [Module F G] (d : Law F) (units : Law Fˣ)
    (H B : G) (Y : Fin 6 → G) (x : F) (m : Fin 6 → F) (z : (G × (Fin 6 → F)) × F),
    uniform d → x ≠ 0 → H ≠ 0 →
    possible (Keyed.enroll units H m) z →
      z.1 = (z.2 • H,m) ∧ z.1.1 ≠ 0 ∧
      (Keyed.numerator B Y z.1.1 m ≠ 0 →
        sameLaw (Option.isSome <$> Keyed.issue d B Y x z.1.1 m) (Keyed.readyCoin d))

end CredProofs.Paper.Issuers

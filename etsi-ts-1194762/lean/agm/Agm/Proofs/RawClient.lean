-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.RawPresentation

/-! # Typed issuance clients for the full-log presentation game

Encoding changes the plain data of an issuance request. The G1 arguments,
their explanations and all groups returned by the issuer are kept. Therefore
a certified algebraic client on typed messages is an algebraic client of
the scalar presentation theorem on every adaptive reply path.
-/

namespace Agm.Bbs
open OracleComp OracleSpec GroupModel.Interaction

variable {F G H Lbl Out Input : Type} {L : Nat} {Raw : Fin L → Type}

inductive RawRequest (H Lbl : Type) (Raw : Fin L → Type) where
  | hash (address : H)
  | h2c (label : Lbl)
  | issue (values : (j : Fin L) → Raw j)
  | coins (n : Nat)

def RawRequest.encoded (enc : (j : Fin L) → Raw j → F) : RawRequest H Lbl Raw → Req H (EReq F Lbl)
  | .hash h => .hash h
  | .h2c l => .env (.h2c l)
  | .issue v => .env (.issue (encodeVector enc v))
  | .coins n => .env (.coins n)

variable (enc : (j : Fin L) → Raw j → F)

abbrev RawResponse (r : RawRequest H Lbl Raw) := Reply F ERep (r.encoded enc)
abbrev RawSpec (F G H Lbl : Type) {Raw : Fin L → Type} (enc : (j : Fin L) → Raw j → F) :=
  explainedSpec F (Grp G) (RawRequest H Lbl Raw) (RawResponse enc)

def encodeExplained (msg : Explained F (RawRequest H Lbl Raw) (Grp G)) :
    Explained F (Req H (EReq F Lbl)) (Grp G) :=
  ⟨⟨msg.value.data.encoded enc, msg.value.groups⟩, msg.coefficients⟩

abbrev scalarSpec (F G H Lbl : Type) := explainedSpec F (Grp G) (Req H (EReq F Lbl)) (Reply F ERep)

def rawClientImpl : QueryImpl (RawSpec F G H Lbl enc) (OracleComp (scalarSpec F G H Lbl)) :=
  fun m => (scalarSpec F G H Lbl).query (encodeExplained enc m)

variable [Field F] [AddCommGroup G] [Module F G]

abbrev RawAlgProver (F G H Lbl : Type) [Field F] [AddCommGroup G] [Module F G]
    {Raw : Fin L → Type} (enc : (j : Fin L) → Raw j → F) (Input Out : Type) :=
  Adversary F (Grp G) Input (RawRequest H Lbl Raw) (RawResponse enc) Out

theorem rawClient_algebraic
    (p : OracleComp (RawSpec F G H Lbl enc) (Explained F Out (Grp G))) (gs : Groups (Grp G))
    (ok : IsAlgebraic gs p) : IsAlgebraic gs (simulateQ (rawClientImpl enc) p) := by
  induction p using OracleComp.inductionOn generalizing gs with
  | pure v => exact ok
  | query_bind m next ih =>
    rw [isAlgebraic_query] at ok
    rw [simulateQ_bind, simulateQ_spec_query, rawClientImpl]
    exact ⟨ok.1, fun reply => ih reply _ (ok.2 reply)⟩

def encodeAlgProver (p : RawAlgProver F G H Lbl enc Input Out) : AlgProver F G H (EReq F Lbl) ERep Input Out where
  main v := simulateQ (rawClientImpl enc) (p.main v)
  algebraic v := rawClient_algebraic enc _ _ (p.algebraic v)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem encodedRequest_arity (r : RawRequest H Lbl Raw) : admitsArity L (r.encoded enc) := by
  cases r <;> simp [RawRequest.encoded, admitsArity, encodeVector]

omit [Field F] [AddCommGroup G] [Module F G] in
theorem encodedClient_admitsArity {α : Type} (p : OracleComp (RawSpec F G H Lbl enc) α) :
    AllQueriesSatisfy (simulateQ (rawClientImpl enc) p) (fun m => admitsArity L m.value.data) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind m next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, rawClientImpl]
    exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨encodedRequest_arity enc m.value.data, ih⟩

omit [Field F] [AddCommGroup G] [Module F G] in
theorem encodedClient_budget {α : Type} (p : OracleComp (RawSpec F G H Lbl enc) α)
    (charged : Req H (EReq F Lbl) → Bool) (q : Nat)
    (hq : IsQueryBoundP p (fun m => charged (m.value.data.encoded enc) = true) q) :
    IsQueryBoundP (simulateQ (rawClientImpl enc) p) (fun m => charged m.value.data = true) q := by
  apply IsQueryBoundP.simulateQ_of_step hq
  · intro m hm
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro m hm
    exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => False.elim (hm h))

end Agm.Bbs

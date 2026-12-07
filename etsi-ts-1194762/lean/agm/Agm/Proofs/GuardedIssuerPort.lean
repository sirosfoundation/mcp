-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.KeyedUnforge

/-! # Public refusal before an algebraic signing request

A publicly ineligible issuance request receives the same empty group reply
as a failed signature. It never advances the recipient's algebraic basis
or consumes a signing query in the reduction.
-/
namespace Agm.Bbs
open OracleComp OracleSpec GroupModel.Interaction

variable {F G H Lbl Out Input : Type} {L : Nat} {Raw : Fin L → Type}
variable (enc : (j : Fin L) → Raw j → F)
variable (allow : ((j : Fin L) → Raw j) → Bool)

def refusedRaw : (r : RawRequest H Lbl Raw) → Option (Message (RawResponse enc r) (Grp G))
  | .issue v => if allow v then none else some ⟨none, fun _ => []⟩
  | _ => none

def filterIssuer : QueryImpl (RawSpec F G H Lbl enc) (OracleComp (RawSpec F G H Lbl enc)) :=
  fun q => match refusedRaw (G := G) enc allow q.value.data with
    | none => (RawSpec F G H Lbl enc).query q
    | some rejection => pure rejection

private theorem refusedRaw_empty (r : RawRequest H Lbl Raw) (y : Message (RawResponse enc r) (Grp G))
    (h : refusedRaw enc allow r = some y) : y.groups = fun _ => [] := by
  cases r with
  | hash _ | coins _ | h2c _ => contradiction
  | issue v => cases hw : allow v <;> simp [refusedRaw, hw] at h
               subst y
               rfl

variable [Field F] [AddCommGroup G] [Module F G]

theorem filterIssuer_algebraic
    (p : OracleComp (RawSpec F G H Lbl enc) (Explained F Out (Grp G))) (gs : Groups (Grp G))
    (valid : IsAlgebraic gs p) : IsAlgebraic gs (simulateQ (filterIssuer enc allow) p) := by
  induction p using OracleComp.inductionOn generalizing gs with
  | pure _ => simpa using valid
  | query_bind q next ih =>
    rw [isAlgebraic_query] at valid
    simp only [simulateQ_bind, simulateQ_spec_query, filterIssuer]
    cases refuse : refusedRaw (G := G) enc allow q.value.data with
    | none =>
      exact (isAlgebraic_query _ _ _).mpr ⟨valid.1,fun y => ih y _ (valid.2 y)⟩
    | some y =>
      rw [pure_bind]
      have h := valid.2 y
      have hx : extend gs y.groups = gs := by
        funext tag
        change gs tag ++ y.groups tag = gs tag
        rw [refusedRaw_empty enc allow _ _ refuse, List.append_nil]
      simpa only [hx] using ih y _ h

def allowedAlgProver (p : RawAlgProver F G H Lbl enc Input Out) : RawAlgProver F G H Lbl enc Input Out where
  main v := simulateQ (filterIssuer enc allow) (p.main v)
  algebraic v := filterIssuer_algebraic enc allow _ _ (p.algebraic v)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem filterIssuer_budget {α : Type} (p : OracleComp (RawSpec F G H Lbl enc) α)
    (charged : RawRequest H Lbl Raw → Bool) (bound : Nat)
    (h : IsQueryBoundP p (fun q => charged q.value.data = true) bound) :
    IsQueryBoundP (simulateQ (filterIssuer enc allow) p) (fun q => charged q.value.data = true) bound := by
  apply IsQueryBoundP.simulateQ_of_step h
  · intro q hc
    cases he : refusedRaw (G := G) enc allow q.value.data with
    | none => simpa only [filterIssuer, he] using (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    | some y => simp [filterIssuer, he]
  · intro q hc
    cases he : refusedRaw (G := G) enc allow q.value.data with
    | none =>
      simp only [filterIssuer, he]
      exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => False.elim (hc h))
    | some y => simp [filterIssuer, he]

end Agm.Bbs

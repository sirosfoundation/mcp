import CredProofs.Schemes.Common
import CredProofs.Lemmas.Probability.Independent
import CredProofs.Model.Partners

/-! App. D.E. Public local tests for all siblings. The issuer predicate and the entitlement log are unnecessary to run the public replay. -/
namespace CredProofs.Security.Concrete.VisibleReplay
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay
open scoped Classical
noncomputable section
variable {A W : Type} {o : Oracle A W} (r : Replay A W o)
    (sh : W → Law (List W))

def visible (k : r.Issuer) (s : r.State) (t : Table A W) : Replay A W o :=
  {r with first := pure ⟨k,s,t,[]⟩, structureOK := fun _ _ _ => True,
          issued := fun _ _ => False, explains := fun _ _ _ _ => False}

variable (h : Phase A W r.Issuer r.State r.Row)
  (n : r.Nonce) (c : r.Tape) (w : r.Words)
local notation "u" => visible r h.issuer h.state h.table
local notation "x" => ((h,n,c) : r.Context)
local notation "y" => ((Phase.mk h.issuer h.state h.table ([] : List r.Row),n,c) : r.Context)

theorem erase (l : List W) (i : Fin r.M) (j : Fin (r.q+r.M)) :
    r.search x w i j l = (u).search y w i j l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Replay.search, ih]
    rfl

theorem on_accept (ok : r.accepts x (r.run x w)) (i : Fin r.M) :
    r.find sh x w i = (u).find sh y w i := by
  have ready : (u).accepts y ((u).run y w) := ⟨trivial,ok.2⟩
  have eq : r.search x w i = (u).search y w i :=
    funext fun j => funext fun l => erase r h n c w l i j
  simp only [Replay.find, ite_eq_right (not_not.mpr ok), ite_eq_right (not_not.mpr ready), eq]
  have loc : (u).location ((u).run y w) i = r.location (r.run x w) i := rfl
  rw [loc]
  cases r.location (r.run x w) i <;> rfl

theorem on_reject (bad : ¬r.accepts x (r.run x w))
    (v : Fin r.M → r.Attempt) (hv : v ∈ support (independent r.M (r.find sh x w))) :
    ∀ i, v i = (none,0) := by
  intro i
  have found := Lemmas.Probability.Independent.possible_coord_of_possible_independent
    (r.find sh x w) hv i
  simpa only [Replay.find, ite_eq_left bad, mem_support_pure_iff] using found
end

end CredProofs.Security.Concrete.VisibleReplay

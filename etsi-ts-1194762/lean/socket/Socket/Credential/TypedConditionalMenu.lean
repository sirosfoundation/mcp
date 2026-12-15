-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedConditionalWallet
import Socket.Credential.TypedPrefixMenu

/-! # Issuance plans whose size depends on a single local parameter

After fixing the public generators and every other setup, prepare a
table with one simulation for each possible branch of this role.
Restoration substitutes the real wallet state in exactly one cell.
The full setup space can be infinite. No independence of the wallet
from any of the public parameters is assumed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

variable (j : d.point.Index) {n : ℕ}

abbrev Env := d.U × Others d.point.S j
abbrev Plan := Conditional.Plan (draw d i p) j

def rest (h : Params d) : Env d j := (h.1,omitAt j h.2)
def whole (z : Env d j) (s : d.point.S j) : Params d :=
  (z.1,insertAt j z.2 s)

@[simp] theorem outside (z : Env d j) (s : d.point.S j) :
    rest d j (whole d j z s) = z := by
  exact congrArg (Prod.mk z.1) (omit_insert j z.2 s)

@[simp] theorem atRole (z : Env d j) (s : d.point.S j) :
    (whole d j z s).2 j = s := givenAt j z.2 s

@[simp] theorem rebuild (h : Params d) :
    whole d j (rest d j h) (h.2 j) = h := by
  exact congrArg (Prod.mk h.1) (insert_omit j h.2)

structure Menu (n : ℕ) where
  branch : Env d j → d.point.S j → Fin n
  table : Env d j → Fin n → ProbComp (Visible d i p)
  realizes : ∀ z s, draw d i p (whole d j z s) =ᵈ table z (branch z s)

variable (a : Menu d i p j n)

def Menu.plan : Plan d i p j where
  Seed := Fin n → Visible d i p
  coins z := packages (Y := fun _ => Visible d i p) (a.table z)
  showAt z s t := t (a.branch z s)
  restore z s t := (fun x => Function.update x (a.branch z s) t) <$>
    packages (Y := fun _ => Visible d i p) (a.table z)
  law z s := by
    refine EvalDistEq.trans ?_ (PrefixView.patch (a.table z) (a.branch z s))
    simp only [bind_map_left]
    exact (a.realizes z s).bind_left _

/-- Only variation in the challenged coordinate has to go through
the menu. The remaining setup values may be used arbitrarily. -/
noncomputable def programs (branch : Env d j → d.point.S j → Fin n)
    (pre : Env d j → Fin n → d.PK → OracleComp (Issuance.Prefix d.F d.A Unit d.L) p.T)
    (ok : ∀ pk h, p.before pk h = pre (rest d j h) (branch (rest d j h) (h.2 j)) pk) :
    Menu d i p j n where
  branch := branch
  table z u := do
    let y ← Issuance.startAt (signer d i) (policy d i)
      (fun pk (_ : Unit) => pre z u pk) ()
    let a ← i.nonce
    pure (exposed d i p (y,a))
  realizes z s := by
    have H : p.before = (fun pk h => pre (rest d j h) (branch (rest d j h) (h.2 j)) pk) :=
      funext fun pk => funext (ok pk)
    unfold draw stateAt
    rw [H,map_bind]
    simp only [map_bind,map_pure]
    unfold Issuance.startAt
    simp only [outside,atRole]
    rfl

/-- Each individual setup type may be enumerated separately. -/
noncomputable def finite [Fintype (d.point.S j)] :
    Menu d i p j (Fintype.card (d.point.S j)) :=
  let f := Fintype.equivFin (d.point.S j)
  programs d i p j (fun _ s => f s) (fun z k pk => p.before pk (whole d j z (f.symm k)))
    (fun pk h => by
      erw [f.symm_apply_apply, rebuild])

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

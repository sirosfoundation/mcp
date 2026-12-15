-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicComposition

/-! # Proof setup may influence issuance through a public choice

Allocate an independent visible signing history for each menu entry.
After seeing the actual setup and the returned wallet state, refresh
the selected coordinate with that state. All other coordinates are
sampled internally. They make no calls to the external issuer. The
number of simulations is the size of the menu. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

variable {n : ℕ}

structure Menu (n : ℕ) where
  pick : Params d → Fin n
  sample : Fin n → ProbComp (Visible d i p)
  valid : ∀ h, exposed d i p <$> stateAt d i p h =ᵈ sample (pick h)

section
variable {A : Type}

/-- Retain the selected value as well as the entire reconstructed tape. -/
theorem patch (a : Fin n → ProbComp A) (j : Fin n) :
    (do let s ← a j
        let t ← packages (Y := fun _ => A) a
        pure (s,Function.update t j s)) =ᵈ
      (do let t ← packages (Y := fun _ => A) a
          pure (t j,t)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have H := (resample (S := fun _ => A) a j).map (fun t => (t j,t))
  simpa only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,Function.update_self]
    using H
end

variable (b : Menu d i p n)

def Menu.view : Exposure d i p where
  Seed := Fin n → Visible d i p
  coins := packages (Y := fun _ => Visible d i p) b.sample
  showAt h t := t (b.pick h)
  restore h s := (fun t => Function.update t (b.pick h) s) <$>
    packages (Y := fun _ => Visible d i p) b.sample
  law h := by
    refine EvalDistEq.trans ?_ (patch b.sample (b.pick h))
    have H := (b.valid h).bind_left fun s => do
      let t ← packages (Y := fun _ => Visible d i p) b.sample
      pure (s,Function.update t (b.pick h) s)
    simpa only [bind_map_left] using H

/-- Only the issuance program needs to factor through the menu.
The post-nonce packet can depend arbitrarily on the full proof setup. -/
noncomputable def programs (pick : Params d → Fin n)
    (pre : Fin n → d.PK → OracleComp (Issuance.Prefix d.F d.A Unit d.L) p.T)
    (ok : ∀ pk h, p.before pk h = pre (pick h) pk) : Menu d i p n where
  pick := pick
  sample j := do
    let y ← Issuance.startAt (signer d i) (policy d i)
      (fun pk (_ : Unit) => pre j pk) ()
    let a ← i.nonce
    pure (exposed d i p (y,a))
  valid h := by
    have H : p.before = (fun pk a => pre (pick a) pk) := funext fun pk => funext (ok pk)
    unfold stateAt
    rw [H,map_bind]
    simp only [map_bind,map_pure]
    rfl

/-- A finite parameter space always gives a mathematical construction.
When that space is large this does not justify efficient projection. -/
noncomputable def exhaustive [Fintype (Params d)] : Menu d i p (Fintype.card (Params d)) :=
  let f := Fintype.equivFin (Params d)
  programs d i p f (fun j pk => p.before pk (f.symm j)) (fun _ _ => by simp)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView

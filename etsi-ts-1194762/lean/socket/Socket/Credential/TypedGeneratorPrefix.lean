-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelativeState

/-! # Issuance after seeing public commitment parameters

The whole pre-nonce interaction can use the commitment parameters.
In particular the wallet can use public generators to choose its
first request and the signing replies to choose later requests.
The projected tape contains the public key, returned wallet state
and nonce. No issuer state or log is supplied to the reader. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

def visiblePlan (a : d.U → ProbComp (Visible d i p)) : Plan d i p where
  Seed := Visible d i p
  coins := a
  showAt _ := id
  restore _ := pure

theorem visible_exact (a : d.U → ProbComp (Visible d i p))
    (ok : ∀ h, exposed d i p <$> stateAt d i p h =ᵈ a h.1) :
    Exact d i p (visiblePlan d i p a) := by
  intro h
  have E := (ok h).map fun v => (v,v)
  simpa only [visiblePlan,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,id] using E

structure Generators where
  before : d.PK → d.U → OracleComp (Issuance.Prefix d.F d.A Unit d.L) p.T
  same : ∀ pk h, p.before pk h = before pk h.1

variable (b : Generators d i p)

noncomputable def sample (u : d.U) : ProbComp (Visible d i p) := do
  let y ← Issuance.startAt (signer d i) (policy d i) b.before u
  let n ← i.nonce
  pure (i.publicKey y.1,y.2.1,n)

theorem sample_eq (h : Params d) :
    exposed d i p <$> stateAt d i p h = sample d i p b h.1 := by
  have H : p.before = (fun pk z => b.before pk z.1) :=
    funext fun pk => funext (b.same pk)
  unfold stateAt
  rw [H,map_bind]
  simp only [map_bind,map_pure]
  rfl

noncomputable def coinsAt := visiblePlan d i p (sample d i p b)

theorem generator_fee : fee d i p (coinsAt d i p b) = 0 := by
  refine exact_fee _ _ _ _ (visible_exact d i p _ ?_)
  intro h
  rw [sample_eq d i p b]

/-- Includes the old fully independent issuer interaction. -/
def ofEarly (e : Early d i p) : Generators d i p where
  before pk _ := e.program pk
  same := e.same

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssueComposition

/-! # Sampling the prefix before seeing the proof parameters

A wallet may choose its signing requests adaptively using previous
signing replies. The first construction only requires that this phase
ignore the later proof setup. A second construction illustrates why
a faithful tape by itself does not imply computational efficiency. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
variable (d : Description)

variable (i : Issuer d) (p : Wallet d i)

abbrev Visible := d.PK × p.T × i.Nonce

def exposed (y : Prefix d i p × i.Nonce) : Visible d i p :=
  (i.publicKey y.1.1,y.1.2.1,y.2)

noncomputable def stateAt (h : Params d) : ProbComp (Prefix d i p × i.Nonce) := do
  let y ← Issuance.startAt (signer d i) (policy d i) p.before h
  let n ← i.nonce
  pure (y,n)

theorem before_law :
    play d i p = setup d >>= fun h => Prod.mk h <$> stateAt d i p h := by
  simp only [play,stateAt,map_bind,map_pure]

/-- The subprogram is independent of proof setup, but may use the
issuer key, the wallet coins and arbitrary adaptive signing replies. -/
structure Early where
  program : d.PK → OracleComp (Issuance.Prefix d.F d.A Unit d.L) p.T
  same : ∀ pk h, p.before pk h = program pk

variable (b : Early d i p)

noncomputable def draw : ProbComp (Prefix d i p × i.Nonce) := do
  let y ← Issuance.startAt (signer d i) (policy d i)
    (fun pk (_ : Unit) => b.program pk) ()
  let n ← i.nonce
  pure (y,n)

theorem early_law (h : Params d) : stateAt d i p h = draw d i p b := by
  have H : p.before = (fun pk _ => b.program pk) := funext fun pk => funext (b.same pk)
  unfold stateAt
  rw [H]
  rfl

noncomputable def Early.tape : Tape d i p where
  Seed := Prefix d i p × i.Nonce
  coins := draw d i p b
  produce _ := id
  faithful h := by
    change id <$> draw d i p b =ᵈ stateAt d i p h
    rw [id_map,early_law d i p b]

/-- No efficiency or automatic admissibility assertion. The table
contains a separate run for every complete public parameter tuple. -/
noncomputable def table [Fintype (Params d)] : Tape d i p :=
  let f := Fintype.equivFin (Params d)
  let a := fun j => stateAt d i p (f.symm j)
  { Seed := Fin (Fintype.card (Params d)) → Prefix d i p × i.Nonce
    coins := packages (Y := fun _ => Prefix d i p × i.Nonce) a
    produce := fun h t => t (f h)
    faithful := fun h => by
      have H := packages_marginal (Y := fun _ => Prefix d i p × i.Nonce) a (f h)
      simpa only [a,Equiv.symm_apply_apply,stateAt] using H }

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

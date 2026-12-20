-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedStateApproximation
import Socket.Credential.ConditionalSupply
import Socket.Credential.BitComposition

/-! # Ordinary local bit games with one simulated issuer interaction

The proof setup may influence the entire signing program. The
projections run one conditional prefix simulation each. A local
reader on literal uniform coins must have an implementation using
the generated public parameters, wallet state and nonce. The
simulation cost of the issuer state is paid once for all roles.
Each local game separately pays for its other public parameters. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

open Individual.BitTape (Bits)

structure Draws where
  length : d.point.Index → ℕ
  publicParams : ∀ j : d.point.Index, Bits (length j) → Env d j

variable (g : Draws d) {l : ℕ}
    (w : Params d → Bits l → Visible d i p)

local notation "m" => d.point.whole
local notation "wp" => (Composite.program (writer d i p))
local notation "sim" => (Conditional.Given.distribution w)
local notation "cer" => (ceremony d.point.methods)

def supply (j : d.point.Index) : Conditional.Given.Supply d.U (Visible d i p) d.point.S j :=
  Conditional.Given.supply j (g.publicParams j) w

noncomputable def publicError (j : d.point.Index) :=
  distance (Independent.auxiliary d.c.setup (cer).params j)
    (g.publicParams j <$> ($ᵗ Bits (g.length j)))

noncomputable def algorithm (j : d.point.Index) :=
  Conditional.Given.algorithm m d.c wp (supply d i p g w j) (d.point.adapter j)

abbrev VisibleReaders :=
  ∀ j : d.point.Index, Conditional.Given.Procedure d.U (Visible d i p)
    d.point.S (d.point.W j)

variable (readers : VisibleReaders d i p)

noncomputable def stateReaders : FamilyAt d i p :=
  fun j => Conditional.Given.read m d.c wp (d.point.adapter j) (readers j)

noncomputable def stateReader := reader d i p (stateReaders d i p readers)
noncomputable def stateBinder := simulatedBinder d i p sim (stateReaders d i p readers)

variable (a : Raw.Roles d.point)
    (ok : ∀ j : d.point.Index, Conditional.Given.Procedure d.U (Visible d i p)
      d.point.S (d.point.W j) → Prop)
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

structure StateClosed : Prop where
  client : ∀ j, (a j).client _ (algorithm d i p g w j)
  factor : ∀ j r, (a j).reader _ (algorithm d i p g w j) r →
    ∃ e, ok j e ∧ Conditional.Given.Factors (supply d i p g w j) e r
  binding : ∀ E, (∀ j, ok j (E j)) → permitted (stateBinder d i p w E)

variable (ε : d.point.Index → ℝ≥0∞) (β : ℝ≥0∞)

theorem stateComposition
    (close : StateClosed d i p g w a ok permitted)
    (know : Raw.localGames d.point a ε)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ E : VisibleReaders d i p,
      let e := stateReader d i p E
      (∀ j, ok j (E j)) ∧
      (Prod.fst <$> PrefixView.audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ PrefixView.failure d i p e ∧
      PrefixView.failure d i p e ≤
        (∑ j, ε j) + (∑ j, publicError d g j) + β + stateCost d i p sim +
          advantage d i p (PrefixView.core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (PrefixView.core d i p e) pk)
        (fun u => u.isRight = true) s := by
  choose r hr using (fun j => know j _ _ (close.client j))
  choose E hE using (fun j => close.factor j (r j) (hr j).1)
  have legal : ∀ j, ok j (E j) := fun j => (hE j).1
  refine ⟨E,legal,PrefixView.marginal d i p _,PrefixView.noRecord d i p _,?_,calls d i p _ s cap⟩
  refine (PrefixView.loss d i p _).trans (add_le_add ?_ le_rfl)
  rw [← Finset.sum_add_distrib]
  refine (charged d i p sim (stateReaders d i p E)
    (fun j => ε j + publicError d g j) ?_).trans
    (add_le_add (add_le_add le_rfl (secure _ (close.binding E legal))) le_rfl)
  intro j
  let v := supply d i p g w j
  let q := (d.point.methods j).setup
  have H := Conditional.Given.transfer m d.c wp sim v
    (d.point.adapter j) (E j) q (r j) (hE j).2
  refine H.trans (add_le_add (hr j).2 ?_)
  exact Conditional.Given.cost (k := cer) d.c j q (g.publicParams j) w
    (fun u => (d.point.adapter j).params u ▸ (d.point.methods j).proof.independent u)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

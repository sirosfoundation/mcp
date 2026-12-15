-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ConditionalChallenge
import Socket.Credential.TypedPublicComposition

/-! # One original signing interaction and a separate projection per role

The real input to the joint reader consists of the public setup,
issuer public key, wallet state and nonce. The state may depend on
the entire public setup. The only use of the issuer state and log is
by the experiment. No common hypothetical table is generated. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

noncomputable def draw (h : Params d) : ProbComp (Visible d i p) :=
  exposed d i p <$> stateAt d i p h

/-- Only the deterministic choice function is used below.
Conditional.start replaces the ordinary coin field by draw at
the actual public parameters. -/
noncomputable def writer : d.point.Writer (Visible d i p) where
  coins := setup d >>= draw d i p
  choose _ h a :=
    let o := p.after a.1 h a.2.1 a.2.2
    ((o.1,a.1),o.2)

local notation "m" => d.point.whole
local notation "wp" => (Composite.program (writer d i p))
local notation "μ" => (draw d i p)

abbrev Transcript := d.U × Parameters (Slots d.S₀ d.S) × Visible d i p
abbrev Joint := Actual m wp
abbrev FamilyAt := Family m wp

def chosen (x : Transcript d i p) :=
  let a := x.2.2
  (p.after a.1 (x.1,x.2.1) a.2.1 a.2.2).1

def collect (x : Transcript d i p) (res : Readings (d.point.request (chosen d i p x)) d.R) :
    PrefixView.Answer d :=
  (Abstract.recover (d.point.request (chosen d i p x)) res).map fun w =>
    (w.1.messages,w.1.credential,w.1.aux,w.2)

variable (e : FamilyAt d i p)

def reader : PrefixView.Reader d i p := fun h a =>
  let x := (h.1,h.2,a)
  collect d i p x <$> packages (fun j => e j x)

def release (z : Joint d i p) : PrefixView.PublicTrial d i p :=
  ((z.1.1,z.1.2.1),z.1.2.2,collect d i p z.1 z.2)

theorem public_law :
    PrefixView.publicPart d i p <$> PrefixView.audit d i p (reader d i p e) =ᵈ
      release d i p <$> Conditional.actual m d.c wp μ e := by
  rw [PrefixView.audit,before_law,setup_eq d]
  simp only [PrefixView.publicPart,reader,Conditional.actual,Conditional.start,Composite.task,
    draw,release,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  erw [bind_assoc,bind_assoc]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  erw [bind_assoc]
  refine EvalDistEq.bind_right (packages ((ceremony d.point.methods).params u)) fun h => ?_
  erw [pure_bind,bind_assoc]
  refine EvalDistEq.bind_right (stateAt d i p (u,h)) fun t => ?_
  erw [pure_bind]

theorem bad (z : Joint d i p)
    (h : PrefixView.miss d i p (release d i p z)) :
    Selected.accepts m wp z.1 ∧ ¬ succeeds m d.c wp z := by
  refine ⟨(Typed.verification d.c d.verify d.phi d.core d.plugins
    (z.1.1,z.1.2.1) (Selected.sent wp z.1).index (Selected.sent wp z.1).issuer
    ((Selected.sent wp z.1).commitments,(Selected.sent wp z.1).proofs)).mpr h.1,?_⟩
  rintro ⟨w,ρ,actualW,valid,opens,_⟩
  apply h.2
  refine ⟨(w.messages,w.credential,w.aux,ρ),?_,valid,opens⟩
  change collect d i p z.1 z.2 = _
  erw [collect,actualW]
  rfl

noncomputable def report := Conditional.binding m wp μ e

theorem aggregate (loss : d.point.Index → ℝ≥0∞)
    (bounds : ∀ j, Pr{let z ← Conditional.localRun m d.c wp μ j (e j)}[
      missed m d.c wp j z] ≤ loss j) :
    PrefixView.readerLoss d i p (reader d i p e) ≤
      (∑ j, loss j) + d.point.breaks (report d i p e) := by
  rw [PrefixView.readerLoss,← prEvent_map,(public_law d i p e).prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (bad d i p)).trans
    (Conditional.aggregate m d.c wp μ e loss bounds)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SelectionParameter

/-! # Separation with a fixed pair of valid credentials

Use one common pair of credentials satisfying the very same public
statement. Only the verifier context changes after observing the
honest setup. All disclosures, the issuer key, predicates, hidden
messages and credentials are fixed before it. The distinguishing
test reads only a public bit of the core proof. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual
open Issue
variable (d : Description) {I : Type} [DecidableEq I]
    (seed : ProbComp I) (label : d.Context → I) (bit : Values d → Bool)

def alt : Exchange.Core d where
  PK := d.PK
  A := d.A
  S := d.S₀ × I
  Y := d.Y₀ × Bool
  verify := d.verify
  prove := annotate seed (fun x => label x.context.1) (fun w => bit w.1) d.core

local notation "K" => alt d seed label bit
local notation "D" => Exchange.install d (alt d seed label bit)

variable (pair : Collusion.Query d) (ctx : I → d.Context)

def requestAt (i : I) : Collusion.Query D where
  statement := { pair.statement with context := ctx i }
  issuer := pair.issuer
  holder := pair.holder
  ok := pair.ok

def plan : Collusion.Play D Unit := fun h =>
  [⟨fun _ _ => pure (requestAt d seed label bit pair ctx (h.2 0).2,(),()),
     fun _ _ _ => ()⟩]

def see (v : Collusion.View D Unit) : Bool :=
  match v.2.1 with
  | [] => false
  | (_,out) :: _ => (out.1.2 0).2

def distribution (b : Bool) :=
  Collusion.experiment D (plan d seed label bit pair ctx) (fun _ => ()) b

variable (names : Function.RightInverse ctx label)
    (diff : ∀ b, bit (pair.holder b).1 = b)

include names diff in
theorem reads (h : Params D) (b : Bool)
    (y : Output D) (hy : y ∈ support (Collusion.respond D b h
      (requestAt d seed label bit pair ctx (h.2 0).2))) :
    (y.2 0).2 = b := by
  simp only [Collusion.respond,Description.protocol,algorithms,present,
    mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hy
  obtain ⟨ρ,_,cd,proof,rest,_,rfl⟩ := hy
  change cd.2 = b
  simp only [Exchange.install,alt,annotate,support_map] at proof
  obtain ⟨y,_,rfl⟩ := proof
  change (if (h.2 0).2 = label (ctx (h.2 0).2)
    then bit (pair.holder b).1 else false) = b
  simp only [names _,eq_self,ite_true,diff]

include names diff in
theorem visible (b : Bool) : see d seed label bit <$> distribution d seed label bit pair ctx b
    =ᵈ (pure b : ProbComp Bool) := by
  let p := distribution d seed label bit pair ctx b
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.map_const p b)
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  apply EvalDistEq.bind_congr_of_support
  intro v hv
  suffices hh : see d seed label bit v = b by rw [hh]
  simp only [distribution,Collusion.experiment,Session.Visible.interact,
    Session.Visible.showWith,plan,Session.run,Session.Visible.answer,pure_bind,
    map_eq_bind_pure_comp,bind_assoc,Function.comp_def,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hv
  obtain ⟨h,_,out,hout,rfl⟩ := hv
  exact reads d seed label bit pair ctx names diff h b out hout

include names diff in
theorem separated :
    Session.tv (distribution d seed label bit pair ctx false)
      (distribution d seed label bit pair ctx true) = 1 := by
  let : MeasurableSpace (Collusion.View D Unit) := ⊤
  let : MeasurableSpace Bool := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  have h := measureETVDist_map_le
    (distribution d seed label bit pair ctx false)
    (distribution d seed label bit pair ctx true) (see d seed label bit) Measurable.of_discrete
  refine le_trans (le_of_eq ?_) h
  rw [← measureETVDist_pure_pure_of_ne (m := ProbComp) (show false ≠ true by decide)]
  exact measureETVDist_congr (visible d seed label bit pair ctx names diff false).symm
    (visible d seed label bit pair ctx names diff true).symm

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest

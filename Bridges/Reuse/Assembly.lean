-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Bridges.Reuse.Core
import Bridges.Reuse.Predicate
import Proofs.Recovery.Forget

/-! Four operations, with distinct premises for honest comparisons
and for the two programs used in recovery. -/

namespace Bridges.Edits
open OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential Socket.Credential.Disclosure.Abstract
open Socket.Credential.Disclosure.Abstract.Selected.Side
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
open Independent Issue Exchange.Relay
attribute [local instance] Description.msgEq
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

open Increment
variable (d : Description) (e f : Extra d)
local notation "O" => (Increment.install d e)
local notation "Nw" => (Increment.install d f)

section
variable (adm : Accepts d) (keep : Join.Policy d)
    (a : ExtraRules d f) (permit : BindingClass d)
    (target : PublicRules (Increment.install d f)) (i : Issue.Issuer (Increment.install d f))
    (w : Issue.Wallet (Increment.install d f) i) (v : PrefixView.Exposure (Increment.install d f) i w)
    (read : Join.Policy (Increment.install d f))
local notation "pairAt" => Extend.pair d f adm keep a permit target i w v read

theorem extendGeneric (F γ ε σ α δ β : ℝ≥0∞) (s : ℕ) :
    Spec.AddPredicate (extension d f (view d.protocol)) pairAt F γ ε σ α δ β s := by
  intro old privateOld ok sim hf hg req
  have both := fun x pk y h => HonestEdit.restorePredicate d f x pk y h F γ ε σ hf hg
    ok sim (old () _ _ (prior_valid d f x pk y h)) (privateOld () _ _ (prior_valid d f x pk y h))
  exact ⟨fun _ z w h => (both z.1 z.2 w h).1,fun _ z w h => (both z.1 z.2 w h).2,
    Proofs.joint _ (Extend.justified d f adm keep a permit target i w v read) α δ β s req⟩

theorem replaceGeneric (F γ ε σ α δ β : ℝ≥0∞) (s : ℕ) :
    Spec.ReplacePredicate (extension d f (view (O).protocol)) (change d e f)
      pairAt F γ ε σ α δ β s := by
  intro cover old privateOld ok sim hf hg req
  have hc := (change_iff d e f).mp cover
  have both := fun x pk y h => HonestEdit.discard d e _ pk _ (hc x pk y h) F ε old privateOld
  have final := fun x pk y h => HonestEdit.restorePredicate d f x pk y h F γ ε σ hf hg
    ok sim (both x pk y h).1 (both x pk y h).2
  exact ⟨fun _ z w h => (final z.1 z.2 w h).1,fun _ z w h => (final z.1 z.2 w h).2,
    Proofs.joint _ (Extend.justified d f adm keep a permit target i w v read) α δ β s req⟩
end

section
variable (target : PublicRules d) (i : Issue.Issuer d)
    (w : Issue.Wallet d i) (v : PrefixView.Exposure d i w)
theorem removeGeneric (F ε α : ℝ≥0∞) (s : ℕ) :
    Spec.RemovePredicate (view (O).protocol) (view d.protocol) (drop d e)
      (retained d target i w v) F ε α s := by
  intro old prev cover earlier projected cap
  have h := (drop_iff d e).mp cover
  obtain ⟨_,_,logged⟩ := Proofs.fromPrefix (p := (retained d target i w v).prefixClient)
    (accounting d i w) (fun e => Relay.Issued.readerLoss_eq d i w v e)
    (earlier _ _ projected) cap
  have both := fun x pk y hx => HonestEdit.discard d e x pk y (h x pk y hx) F ε old prev
  exact ⟨fun _ z w ok => (both z.1 z.2 w ok).1,fun _ z w ok => (both z.1 z.2 w ok).2,
    Proofs.forgetKnowledge (eraseOpening d target) (eraseSound d target)
      (fun _ _ ok => ok) earlier,_,logged⟩
end

end
end Bridges.Edits

namespace Bridges.CoreChange
open OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential Socket.Credential.Disclosure.Abstract
open Socket.Credential.Disclosure.Abstract.Selected.Side
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
open Independent Issue Exchange.Relay
attribute [local instance] Description.msgEq
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

open Shared
variable (d : Description) (k : Core d) (g : PublicSampler.Law d)
    (h : PublicSampler.Law (install d k))
local notation "D" => (install d k)

theorem replaceGeneric (a : PrefixView.CoreRules D) (b : Family.Admissible d)
    (permit : Family.Permitted d) (target : PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Join.Policy D)
    (F c ε δ μ ν α η β : ℝ≥0∞) (s : ℕ) :
    Spec.ReplaceCore (comparison d k g h)
      (Replacement.pair D a b permit target i w v read) F c ε δ μ ν α η β s := by
  intro earlier safe privateOld privateCore cover req
  have both := HonestEdit.swap d g k h F c ε δ μ ν earlier safe privateOld privateCore cover
  exact ⟨fun _ z w ok => (both z.1 z.2 w ok).1,fun _ z w ok => (both z.1 z.2 w ok).2,
    Proofs.joint _ (Replacement.justified D a b permit target i w v read) α η β s req⟩

end
end Bridges.CoreChange

-- Adapted from MatrixCore, MatrixAdd, MatrixChange, MatrixFamilyRecovery and FamilyAssembly. See NOTICE for the original copyright.
-- SPDX-License-Identifier: Apache-2.0
import Bridges.StatementCorrespondence.ReplaceCore
import Bridges.StatementCorrespondence.Edits
import Bridges.StatementCorrespondence.Composition

/-! Re-express the five operations and the two recovery applications in
their original vocabulary. The statements are taken from the named source
modules. The proofs use the new specification routes. The separate audit
compares the elaborated types to the original declarations. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Shared
variable (d : Description) (k : Core d)
local notation "D" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

theorem reuseFamilyFromSpec (g : PublicSampler.Law d) (h : PublicSampler.Law D)
    (F δc ε δp μ ν : ℝ≥0∞)
    (earlier : d.protocol.Failure F) (safe : (headLaw).proof.Failure δc)
    (privateOld : (PublicSampler.protocol d g).Private ε)
    (privateCore : (headLaw).proof.Private δp)
    (cover : ∀ x key y, (D).task.relation () (x,key) y →
      ∃ old t pay δ, d.task.relation () (x,old) t ∧
        Agrees d x t.1 t.2.2 y.1 y.2.2 pay ∧ Simulates d pay δ ∧
        Pays d pay δ + commitmentTV d x t.1 y.1 + Pays d pay δ ≤ μ ∧
        distance (g.output x old) (h.output x key) ≤ ν)
    (a : PrefixView.CoreRules D) (b : Family.Admissible d) (permit : Family.Permitted d)
    (α η β : ℝ≥0∞) (target : PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Join.Policy D)
    (presentation : ∀ T (p : Relay.Writer D T), target.prover T p →
      Family.Closed D p a b permit (Family.acceptPublic D target))
    (issuance : Family.Closed D (PrefixView.client D i w v) a b permit read)
    (core : (Relay.cd D).Knowledge (pure ()) a α)
    (family : (Family.openedGame d).Knowledge (pure ()) b η)
    (binding : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + (η + β)
    (D).protocol.Failure (F + δc + μ) ∧
    (PublicSampler.protocol D h).Private (δp + (μ + ε + ν)) ∧
    (D).task.Knowledge (pure ()) target err ∧
    ∃ r : Relay.Reader D v.Seed, read _ (PrefixView.client D i w v) r ∧
      Join.Logged D i w err s (PrefixView.reader D i w v r) :=
  Bridges.CoreChange.replacement d k g h a b permit target i w v read
    F δc ε δp μ ν α η β s earlier safe privateOld privateCore
    ((Bridges.CoreChange.cover_iff d k g h μ ν).mpr cover)
    ⟨(Bridges.Replacement.public_iff D a b permit target i w v read).mpr presentation,
     (Bridges.Replacement.issuance_iff D a b permit target i w v read).mpr issuance,
     core,family,binding,cap⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)

theorem addOneFromSpec (F γ ε σ : ℝ≥0∞)
    (old : d.protocol.Failure F) (privateOld : d.protocol.Private ε)
    (localOk : FailureOn d e γ) (localSim : PrivateOn d e σ) (hf : F ≤ 1) (hg : γ ≤ 1)
    (adm : Accepts d) (keep : Exchange.Join.Policy d)
    (a : ExtraRules d e) (permit : BindingClass d)
    (target : Exchange.PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Exchange.Join.Policy D)
    (presentation : ∀ T (p : Writer D T), target.prover T p →
      Eligible d e p adm keep a permit (Exchange.Family.acceptPublic D target))
    (issuance : Eligible d e (PrefixView.client D i w v) adm keep a permit read)
    (α δ β : ℝ≥0∞)
    (prev : Earlier d adm keep α)
    (next : (nativeGame d e).Knowledge (pure ()) a δ)
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + (δ + β)
    (D).protocol.Failure (F + (1-F) * γ) ∧
    (D).protocol.Private (ε + σ) ∧
    (D).task.Knowledge (pure ()) target err ∧
    ∃ r : Exchange.Relay.Reader D v.Seed, read _ (PrefixView.client D i w v) r ∧
      Exchange.Join.Logged D i w err s (PrefixView.reader D i w v r) :=
  Bridges.Edits.add d e adm keep a permit target i w v read F γ ε σ α δ β s
    old privateOld localOk localSim hf hg
    ⟨(Bridges.Extend.public_iff d e adm keep a permit target i w v read).mpr presentation,
     (Bridges.Extend.issuance_iff d e adm keep a permit target i w v read).mpr issuance,
     prev,next,safe,cap⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable (d : Description) (e f : Extra d)
local notation "D" => (install d f)

theorem replaceOneFromSpec (F γ ε σ : ℝ≥0∞)
    (old : (install d e).protocol.Failure F) (privateOld : (install d e).protocol.Private ε)
    (cover : CoversChange d e f) (localOk : FailureOn d f γ)
    (localSim : PrivateOn d f σ) (hf : F ≤ 1) (hg : γ ≤ 1)
    (adm : Accepts d) (keep : Exchange.Join.Policy d)
    (a : ExtraRules d f) (permit : BindingClass d)
    (target : Exchange.PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Exchange.Join.Policy D)
    (presentation : ∀ T (p : Writer D T), target.prover T p →
      Eligible d f p adm keep a permit (Exchange.Family.acceptPublic D target))
    (issuance : Eligible d f (PrefixView.client D i w v) adm keep a permit read)
    (α δ β : ℝ≥0∞)
    (prev : Earlier d adm keep α)
    (next : (nativeGame d f).Knowledge (pure ()) a δ)
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + (δ + β)
    (D).protocol.Failure (F + (1-F) * γ) ∧
    (D).protocol.Private (ε + σ) ∧
    (D).task.Knowledge (pure ()) target err ∧
    ∃ r : Exchange.Relay.Reader D v.Seed, read _ (PrefixView.client D i w v) r ∧
      Exchange.Join.Logged D i w err s (PrefixView.reader D i w v r) :=
  Bridges.Edits.replace d e f adm keep a permit target i w v read F γ ε σ α δ β s
    ((Bridges.Edits.change_iff d e f).mpr cover) old privateOld localOk localSim hf hg
    ⟨(Bridges.Extend.public_iff d f adm keep a permit target i w v read).mpr presentation,
     (Bridges.Extend.issuance_iff d f adm keep a permit target i w v read).mpr issuance,
     prev,next,safe,cap⟩

theorem removeOneFromSpec (F ε : ℝ≥0∞)
    (old : (install d e).protocol.Failure F) (privateOld : (install d e).protocol.Private ε)
    (cover : ∀ x pk v, d.task.relation () (x,pk) v → CoveredAt d e x pk v)
    (target : Exchange.PublicRules d) (i : Issue.Issuer d)
    (w : Issue.Wallet d i) (v : PrefixView.Exposure d i w)
    (α : ℝ≥0∞)
    (retained : Earlier d target.prover (Exchange.Family.acceptPublic d target) α)
    (projected : target.prover _ (PrefixView.client d i w v))
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    d.protocol.Failure F ∧ d.protocol.Private ε ∧
    d.task.Knowledge (pure ()) target α ∧
    ∃ r : PrefixView.Reader d i w, Exchange.Join.Logged d i w α s r :=
  Bridges.Edits.remove d e target i w v F ε α s old privateOld
    ((Bridges.Edits.drop_iff d e).mpr cover) retained projected cap

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue Exchange.Family
set_option maxHeartbeats 3600000
attribute [local instance] Description.msgEq

variable (d : Description) {n : ℕ} (ρ : Fin n → Fin d.P)
open Exchange
local notation "D" => (select d ρ)
variable (k : Exchange.Core (select d ρ))
local notation "new" => (Exchange.install D k)
variable (scheme : Issue.Issuer (Exchange.install (select d ρ) k))
    (p : Issue.Wallet (Exchange.install (select d ρ) k) scheme)
    (b : Issue.Early (Exchange.install (select d ρ) k) scheme p)
    (a : PrefixView.CoreRules (Exchange.install (select d ρ) k))
    (u : RulesFor d)
    (joint : PublicRules (Exchange.install (select d ρ) k))
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "bare" => (coreSystem d.c k.verify k.prove)
local notation "modules" => (pluginSystems d.c d.phi d.plugins)
local notation "protocol" => (system d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "installed" => (links d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "translated" => (internal d.c k.verify (Description.phi D) k.prove (Description.plugins D) joint)
local notation "prefix" => (PrefixView.early new scheme p b)

theorem assembleFromSpec (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞) (β : ℝ≥0∞)
    (coreProof : Laws bare a α δ₀)
    (plugins : ∀ j, j ∈ Set.range ρ → Laws (modules j) (u j) (ε j) (δ j))
    (closed : Composite.Closed protocol d.c installed (combine a (rules d ρ u)) translated permitted)
    (issued : PrefixView.Closed new scheme p prefix (combine a (rules d ρ u)) permitted)
    (hide : d.c.PublicHiding)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (calls : ∀ pk h, IsQueryBoundP (p.before pk h) (fun x => x.isRight = true) s) :
    (new).protocol.Complete ∧
    (new).task.Knowledge (pure ()) joint (α + (∑ j, ε (ρ j)) + β) ∧
    (new).protocol.Private (δ₀ + ∑ j, δ (ρ j)) ∧
    ∃ e : PrefixView.Reader new scheme p,
      (Prod.fst <$> PrefixView.audit new scheme p e =ᵈ Issue.play new scheme p) ∧
      Issue.win new scheme p ≤ PrefixView.failure new scheme p e ∧
      PrefixView.failure new scheme p e ≤
        α + (∑ j, ε (ρ j)) + β + Issue.advantage new scheme p (PrefixView.core new scheme p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new scheme p (PrefixView.core new scheme p e) pk)
        (fun x => x.isRight = true) s :=
  Bridges.Composition.assemble d ρ k scheme p b a u joint permitted α δ₀ ε δ β s
    ((Bridges.provider_iff bare a α δ₀).mpr coreProof)
    (fun j hj => (Bridges.provider_iff (modules j) (u j) _ _).mpr (plugins j hj))
    ((Bridges.Composition.public_iff d ρ k scheme p b a u joint permitted).mpr closed)
    ((Bridges.Composition.issuance_iff d ρ k scheme p b a u joint permitted).mpr issued)
    hide secure calls

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
variable (b : Admissible d) (permit : Permitted d)
variable (α ε β : ℝ≥0∞) (k : Core d)
local notation "Nw" => (install d k)

theorem substituteFromSpec {U : Type} (q : Writer Nw U) (x : PrefixView.CoreRules Nw)
    (read : Join.Policy Nw) (closed : Closed Nw q x b permit read)
    (core : (cd Nw).Knowledge (pure ()) x α)
    (family : (openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) :
    Join.Certified Nw read (α + (ε + β)) q :=
  Bridges.Replacement.replacement d b permit k x read q α ε β closed core family safe

theorem substituteIssuedFromSpec (i : Issue.Issuer Nw) (w : Issue.Wallet Nw i)
    (v : PrefixView.Exposure Nw i w) (x : PrefixView.CoreRules Nw)
    (read : Join.Policy Nw)
    (closed : Closed Nw (PrefixView.client Nw i w v) x b permit read)
    (core : (cd Nw).Knowledge (pure ()) x α)
    (family : (openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    ∃ e : Relay.Reader Nw v.Seed, read _ (PrefixView.client Nw i w v) e ∧
      Join.Logged Nw i w (α + (ε + β)) s (PrefixView.reader Nw i w v e) :=
  Bridges.CoreChange.issued d k b permit α ε β i w v x read s
    ((Bridges.Replacement.eligible Nw x b permit (fun _ _ => True) read _).mpr closed)
    core family safe cap

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

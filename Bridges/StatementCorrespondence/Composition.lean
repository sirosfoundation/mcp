import Bridges.ExistingDefinitions.Closures

namespace Bridges.Composition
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

open Selection
variable (d : Description) {n : ℕ} (ρ : Fin n → Fin d.P)
local notation "D" => (Selection.select d ρ)
variable (k : Exchange.Core (Selection.select d ρ))
local notation "new" => (Exchange.install D k)
variable (scheme : Issue.Issuer (Exchange.install (Selection.select d ρ) k))
    (p : Issue.Wallet (Exchange.install (Selection.select d ρ) k) scheme)
    (b : Issue.Early (Exchange.install (Selection.select d ρ) k) scheme p)
    (a : PrefixView.CoreRules (Exchange.install (Selection.select d ρ) k))
    (u : RulesFor d)
    (joint : PublicRules (Exchange.install (Selection.select d ρ) k))
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "bare" => (coreSystem d.c k.verify k.prove)
local notation "modules" => (pluginSystems d.c d.phi d.plugins)
local notation "protocol" => (system d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "installed" => (links d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "translated" => (internal d.c k.verify (Description.phi D) k.prove (Description.plugins D) joint)
local notation "prefix" => (PrefixView.early new scheme p b)
local notation "laws" => (combine a (Selection.rules d ρ u))

def instanceData : Spec.Assembly d.P where
  core := method bare a
  members j := method (modules j) (u j)
  result := ⟨view (new).protocol,game (new).task (pure ()) joint⟩
  issuer := live new scheme p
  binding := binding new permitted
  presentation := Closures.publicSide protocol d.c installed laws (fun _ => id)
    (fun _ => read d.c k.verify (Description.phi D) k.prove (Description.plugins D)) id
  issuance := Closures.prefixSide new scheme p prefix laws permitted
  Value := d.F
  Front := d.U × d.G
  shown x := d.c.setup >>= fun t => Prod.mk t <$> (d.c.apply t x <$> d.c.coins t)

local notation "dataAt" => (instanceData d ρ k scheme p b a u joint permitted)

theorem public_iff :
    (dataAt).presentation.Closed ↔ Composite.Closed protocol d.c installed laws translated permitted :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.localClient,h.jointReader,h.binds⟩⟩

theorem issuance_iff :
    (dataAt).issuance.Closed ↔ PrefixView.Closed new scheme p prefix laws permitted :=
  Closures.prefix_iff new scheme p prefix laws permitted

theorem assemble (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞) (β : ℝ≥0∞) (s : ℕ) :
    Spec.Composition ρ dataAt α δ₀ ε δ β s := by
  intro coreProof plugins closed issued hide secure calls
  exact Exchange.substitute D k scheme p b a (Selection.rules d ρ u) joint permitted
    α δ₀ (ε ∘ ρ) (δ ∘ ρ) β ((provider_iff bare a α δ₀).mp coreProof)
    (fun j => (provider_iff (modules (ρ j)) (u (ρ j)) _ _).mp (plugins (ρ j) ⟨j,rfl⟩))
    ((public_iff d ρ k scheme p b a u joint permitted).mp closed)
    ((issuance_iff d ρ k scheme p b a u joint permitted).mp issued)
    hide secure s calls

end
end Bridges.Composition

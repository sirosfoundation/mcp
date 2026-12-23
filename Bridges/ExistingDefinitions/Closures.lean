import Spec.Presentation.Composition
import Bridges.ExistingDefinitions.Routes
import Socket.Credential.FamilyAssembly

namespace Bridges.Closures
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

section
open Selected
variable {F R U G PK A Context I : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
    {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G)
    {X W : Fin (P+1) → Type}
    {f : ∀ i, Individual.Task U (S i) (X i) (Y i) (W i)}
    (d : ∀ i, Installed m c i (f i))
    (rules : ∀ i, Individual.Admissible Unit (S i) (U × X i) (Y i) (W i))
    [DecidableEq F]

local notation "ad" => (fun i => Installed.toAdapter (d i))
local notation "rr" => singleRules (k := k) c rules

def publicSide {g : Spec.Game} {b : Spec.Binding}
    (client : ∀ T, g.Client T → Individual.Prover Unit (U × Parameters S) (I × PK)
      ((Fin N → G) × Parameters Y) T)
    (out : ∀ T, Individual.Extractor Unit (U × Parameters S) T (Composite.Witness m) → g.Reader T)
    (send : Composite.BindingProgram U F R → b.Client) : Spec.PublicClosure g b where
  Role := Fin (P+1)
  Readers T _ := Extractors U T S W
  localClient T q i := (rules i).prover _ (projected m c (Composite.program (client T q)) ad i)
  admitted T q := Admitted m c (Composite.program (client T q)) ad rr
  assemble T q r := out T (Composite.extractor m (client T q)
    (build m c (Composite.program (client T q)) ad r))
  report T q r := send (Selected.Side.binding m (Composite.program (client T q))
    (build m c (Composite.program (client T q)) ad r))
end

section
variable (d : Description) (i : Issue.Issuer d) (w : Issue.Wallet d i)
    (v : PrefixView.Exposure d i w) (rules : PrefixView.RulesAt d)
    (permit : Family.Permitted d)

def prefixSide : Spec.PrefixClosure (binding d permit) where
  Role := d.point.Index
  Readers := PrefixView.Listeners d i w v
  localClient j := (rules j).prover _ (d.point.split (PrefixView.client d i w v) j)
  admitted := PrefixView.admissible d i w v rules
  report := d.point.report (PrefixView.client d i w v)

theorem prefix_iff :
    (prefixSide d i w v rules permit).Closed ↔ PrefixView.Closed d i w v rules permit :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.client,h.binding⟩⟩
end

end
end Bridges.Closures

import Spec.Presentation.Algorithms
import Bridges.ExistingDefinitions.Joint

namespace Bridges.Providers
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

variable {F R U G Context T : Type} {L N P : ℕ}
    (c : Spec.Commitment F R U G) (a : Spec.Core F R U G Context L N)
    (f : Spec.Family F R U G Context L N P) (dummy : F) [DecidableEq F]

local notation "D" => (description c a f dummy)

open Spec.Presentation
local notation "r" => (statement c a f dummy)

theorem setup_eq : realSetup c a f = (D).protocol.setup := by
  simp only [realSetup,samples_eq]
  rfl

theorem simulatorSetup_eq : simSetup c a f = (D).protocol.simulated := by
  simp only [simSetup,samples_eq]
  rfl

variable (h : Spec.Presentation.Parameters a f) (z : Spec.Request f) (pk : a.Key)
    (w : Spec.Presentation.Witness a f) (π : Spec.Presentation.Packet a f)

theorem prove_eq : Spec.Presentation.present c a f h z pk w =
    (D).protocol.prove h () (r z,pk) w := by
  simp only [Spec.Presentation.present,samples_eq]
  rfl

theorem simulate_eq : Spec.Presentation.simulate c a f dummy h z pk =
    (D).protocol.simulate h () (r z,pk) := by
  simp only [Spec.Presentation.simulate,samples_eq]
  rfl

theorem verify_iff : verify a f h z pk π ↔ (D).task.check () h (r z,pk) π := Iff.rfl

local notation "V" => (Spec.Presentation.view c a f dummy)

theorem honest_eq : (V).honest () (z,pk) w = (D).protocol.honest () (r z,pk) w := by
  simp only [Spec.Presentation.view,setup_eq c a f dummy,prove_eq c a f dummy]
  rfl

theorem simulated_eq : (V).simulate () (z,pk) = (D).protocol.fake () (r z,pk) := by
  simp only [Spec.Presentation.view,simulatorSetup_eq c a f dummy,simulate_eq c a f dummy]
  rfl

theorem private_iff (δ : ℝ≥0∞) : (V).Private δ ↔ (D).protocol.Private δ := by
  constructor
  · rintro pass ⟨⟩ ⟨x,key⟩ t ok
    have result := pass () (unpack c a f dummy x,key) t ok
    erw [honest_eq c a f dummy (unpack c a f dummy x) key t, simulated_eq c a f dummy (unpack c a f dummy x) key] at result
    exact result
  · rintro pass ⟨⟩ ⟨x,key⟩ t ok
    erw [honest_eq c a f dummy x key t,simulated_eq c a f dummy x key]
    exact pass () (r x,key) t ok

theorem complete_iff : (V).Complete ↔ (D).protocol.Complete := by
  constructor
  · rintro pass ⟨⟩ ⟨x,key⟩ t ok
    have result := pass () (unpack c a f dummy x,key) t ok
    erw [honest_eq c a f dummy (unpack c a f dummy x) key t] at result
    exact result
  · rintro pass ⟨⟩ ⟨x,key⟩ t ok
    erw [honest_eq c a f dummy x key t]
    exact pass () (r x,key) t ok

theorem failure_iff (δ : ℝ≥0∞) : (V).Failure δ ↔ (D).protocol.Failure δ := by
  constructor
  · rintro pass ⟨⟩ ⟨x,key⟩ t ok
    have result := pass () (unpack c a f dummy x,key) t ok
    erw [honest_eq c a f dummy (unpack c a f dummy x) key t] at result
    exact result
  · rintro pass ⟨⟩ ⟨x,key⟩ t ok
    erw [honest_eq c a f dummy x key t]
    exact pass () (r x,key) t ok

end
end Bridges.Providers

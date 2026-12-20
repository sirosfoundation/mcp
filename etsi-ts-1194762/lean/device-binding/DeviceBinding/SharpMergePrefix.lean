-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowSingle

/-! Public replay of the three firstThree writes. The guard checks exactly the three addresses of the internal packet. An early stop keeps the prior cache. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (i : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p)
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D)

def applyThree (q : Fin 3 → Address L N D) (a b c : Option FieldWord) :=
  Function.update (Function.update (Function.update σ (q 0) a) (q 1) b) (q 2) c

def priorThree (q : Fin 3 → Address L N D) :=
  (σ (q 0)).isSome || (σ (q 1)).isSome || (σ (q 2)).isSome

def firstThree (y : Honest.Result L N D) : Honest.Result L N D :=
  match y.1 with
  | none => (none, σ)
  | some o =>
    let q := readQueries p i hash o
    if priorThree σ q then (none, σ)
    else (some o, applyThree σ q (y.2 (q 0)) (y.2 (q 1)) (y.2 (q 2)))

local notation "Q" => queries p i hash cyclic w r
local notation "A" => answer p i hash cyclic w r
local notation "E" => (fun _ : Address L N D => (none : Option FieldWord))

theorem installPrefix (free : ∀ j, σ (Q j) = none) (a b c : FieldWord) :
    firstThree p i hash σ (Privacy.install p i hash E ⟨A a b c,a,b,c⟩) =
      Privacy.install p i hash σ ⟨A a b c,a,b,c⟩ := by
  obtain ⟨ba,ca,cb⟩ := distinct_queries p i hash cyclic w r
  simp only [firstThree,Privacy.install,Honest.readback,priorThree,free,Option.isSome_none,
    Bool.false_or,Bool.false_eq_true,ite_false,applyThree,Function.update_self,
    Function.update_of_ne (Ne.symm ba),Function.update_of_ne (Ne.symm ca),
    Function.update_of_ne (Ne.symm cb)]

theorem prefixLaw (free : ∀ j, σ (Q j) = none) :
    firstThree p i hash σ <$> readPacket p i hash cyclic w E r =
      readPacket p i hash cyclic w σ r := by
  by_cases pass : keep p w r.t r.rho = true
  · rw [Privacy.read_install p i hash cyclic w r E (fun _ => rfl) pass,
      Privacy.read_install p i hash cyclic w r σ free pass]
    simp only [map_bind,map_pure,installPrefix p i hash cyclic w r σ free]
  · simp only [readPacket,ite_eq_right pass,map_pure]
    rfl

end DeviceBinding.SharpVec.WithPm.OnePass

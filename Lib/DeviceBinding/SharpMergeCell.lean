-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowSingle

/-! One old tagged cell restricts a single commitment randomizer. For PM we cover every possible first message, so the bound is charged before deciding whether the last call occurs. -/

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

local notation "Q" => queries p i hash cyclic w r
local notation "S" => statement p i hash pm w r
def matchesCell : Hash L N D → Prop
  | .inr a => ∃ j, Q j = a
  | .inl b => ∃ t, pm.payload S t = b

theorem samePrefix {u : Draw p} {j l : Fin 3}
    (eq : Q j = queries p i hash cyclic w u l) :
    r.rho p.date.position = u.rho p.date.position := by
  have point : (prepared p i hash w r).points.commitments p.date.position =
      (prepared p i hash w u).points.commitments p.date.position := by
    fin_cases j <;> fin_cases l <;> simp only [queries] at eq
    all_goals try contradiction
    · exact congrArg (fun f : Front L N D => f.points.commitments p.date.position)
        (Address.holder.inj eq).1
    · exact congrArg (fun f : Front L N D => f.points.commitments p.date.position)
        (Address.validity.inj eq).1
    · exact congrArg DateRangePortStatement.commitment
        (p.date.payload_inj (Address.date.inj eq)).1
  exact cyclic.injective (add_left_cancel point)

def coordinate (j : Fin k) : Hash L N D → Fin N
  | .inr _ => p.date.position
  | .inl _ => pm.positions j

theorem sameBlinding (u : Draw p) (j : Fin k) (cell : Hash L N D)
    (hr : matchesCell p i hash pm cyclic w r cell)
    (hu : matchesCell p i hash pm cyclic w u cell) :
    r.rho (coordinate p pm j cell) = u.rho (coordinate p pm j cell) := by
  cases cell with
  | inr a =>
    obtain ⟨_,e⟩ := hr
    obtain ⟨_,f⟩ := hu
    exact samePrefix p i hash cyclic w r (e.trans f.symm)
  | inl a =>
    obtain ⟨_,e⟩ := hr
    obtain ⟨_,f⟩ := hu
    have eq := congrArg (fun s : PolynomialPseudonymPortStatement k => s.commitments j)
      (pm.payload_inj (e.trans f.symm)).1
    exact cyclic.injective (add_left_cancel eq)

end DeviceBinding.SharpVec.WithPm.OnePass

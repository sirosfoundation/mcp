-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PmLastPrivacy
import Socket.Credential.FamilyScreen

/-! One additional public label is enough for the native PM lookup.
An abort is a real result. A failed label choice is an outer none. -/

namespace DeviceBinding.DatePm.Last
open Socket Star AcceptedTranscript AcceptedTranscript.G2 OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N k : ℕ} (pm : PolynomialPseudonymPortConfig N k)
    (pg : PedGens BlsG1) (s : PolynomialPseudonymPortStatement k)
local notation "M" => Pseudonym.Openings BLSScalar k
local notation "T" => Pseudonym.First BlsG1 k
local notation "Pre" => Pseudonym.representation pg (pm.native s)

open Socket.Credential
variable (σ : Table) (w : Pseudonym.Openings BLSScalar k)
    (book : Finset FieldWord)

def Covers : Prop := ∀ j c, σ j = some c → c ∈ book

def test (i : Option FieldWord) (t : T) (c : FieldWord) (m : M) :
    ProbComp (Option (Result k)) :=
  if i = σ (pm.payload s t) then some <$> finish pm s σ t c m else pure none

noncomputable def attempt : ProbComp (Option (Result k)) := do
  let i ← Screen.draw book
  let a ← $ᵗ FieldWord
  let c := i.getD a
  let z ← $ᵗ M
  test pm s σ i (rebuild pm pg s c z) c z

local notation "Check" => test pm s σ
local notation "I" => Screen.draw book
local notation "A" => attempt pm pg s σ book
local notation "paid" => (Screen.priced book)

theorem label (m : M) (a : FieldWord) (cover : Covers σ book) :
    (I >>= fun i => Check i (Pre m) (i.getD a) (shift w (i.getD a) m)) =ᵈ
      (finish pm s σ (Pre m) (reply pm s σ a (Pre m))
        (shift w (reply pm s σ a (Pre m)) m) >>= paid) :=
  Screen.single book (σ (pm.payload s (Pre m))) (cover _)
    (fun i => finish pm s σ (Pre m) (i.getD a) (shift w (i.getD a) m))

theorem attempt_law (ok : Pseudonym.ValidWitness pg (pm.native s) w) (cover : Covers σ book) :
    A =ᵈ (real pm pg s σ w >>= paid) := by
  let f (i : Option FieldWord) (a : FieldWord) (m : M) :=
    Check i (Pre m) (i.getD a) (shift w (i.getD a) m)
  have change : A =ᵈ (I >>= fun i => ($ᵗ FieldWord) >>= fun a => ($ᵗ M) >>= f i a) := by
    refine EvalDistEq.bind_right _ fun i => EvalDistEq.bind_right _ fun a => ?_
    exact (Response.fresh Pre (rebuild pm pg s) (shift w) (consistent pm pg s w ok)
      (i.getD a) (Check i)).symm
  refine change.trans ((EvalDistEq.bind_bind_swap _ _ _).trans ?_)
  refine EvalDistEq.trans ?_ ((reorder pm pg s σ w).bind_left paid).symm
  simp only [Response.play,bind_assoc]
  refine EvalDistEq.bind_right _ fun a => (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_right _ fun m => label pm pg s σ w book m a cover

end DeviceBinding.DatePm.Last

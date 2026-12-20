-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.CompositeSystem

/-! # Recovering an actual witness for the chosen statement

The joint extractor uses the input public setup and the prover tape
to reconstruct the statement and packet. It returns a witness for
the exact chosen index. The stronger fact about the openings is used
internally, so the public relation needs only the conditions on the
signed vector and the additional witnesses. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Composite

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G)

local notation "PP" => U × Parameters S
local notation "Claim" => I × PK
local notation "Output" => (Fin N → G) × Parameters Y
local notation "Wit" => Witness m

variable (b : Individual.Prover Unit (U × Parameters S) (I × PK)
    ((Fin N → G) × Parameters Y) T)

def program : Client U G PK I T N S Y where
  coins := b.coins
  prove u s t :=
    let z := b.choose () (u,s) t
    ⟨z.1.1,z.1.2,z.2.1,z.2.2⟩

local notation "Base" => U × Parameters S × T

def decode (x : Base) (w : Readings (active m (program b) x) R) : Option Wit :=
  (recover (active m (program b) x) w).map
    (fun z => ⟨(sent (program b) x).index,z.1⟩)

def extractor (e : Family m (program b)) : Individual.Extractor Unit PP T Wit :=
  fun _ p t =>
    let x := (p.1,p.2,t)
    decode m b x <$> packages (fun i => e i x)

def release (z : Actual m (program b)) :=
  ((),(z.1.1,z.1.2.1),z.1.2.2,decode m b z.1 z.2)

variable (e : Family m (program b))

theorem trial_law :
    (task m c).trial (pure ()) b (extractor m b e) =
      release m b <$> actual m c (program b) e := by
  simp only [Individual.Task.trial,task,actual,original,extractor,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,pure_bind]
  rfl

theorem bad (z : Actual m (program b))
    (h : (task m c).bad b (release m b z)) :
    accepts m (program b) z.1 ∧ ¬ succeeds m c (program b) z := by
  refine ⟨h.1,?_⟩
  rintro ⟨w,ρ,actualW,valid,_⟩
  apply h.2
  refine ⟨⟨(sent (program b) z.1).index,w⟩,?_,w,rfl,valid⟩
  change decode m b z.1 z.2 = _
  erw [decode,actualW]
  rfl

theorem extraction :
    (task m c).error (pure ()) b (extractor m b e) ≤
      Pr{let z ← actual m c (program b) e}[accepts m (program b) z.1 ∧
        ¬ succeeds m c (program b) z] := by
  rw [Individual.Task.error,trial_law,prEvent_map]
  exact prEvent_mono _ _ _ (bad m c b)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Composite

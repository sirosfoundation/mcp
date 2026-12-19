-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmVerifier
import DeviceBinding.SharpVecComplete
import DeviceBinding.PolynomialPseudonymPort

/-! Present one holder credential with a polynomial pseudonym on the
very same ordered openings. Both preparatory failures are visible. -/

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 690000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

def nym : BlsG1 :=
  Pseudonym.polynomialValue pm.scopeScalar
    (fun j => w.value (p.layout.pos (pm.positions j))) • pm.scopePoint

structure Valid (x : BLSScalar) : Prop where
  original : Ready p w x
  admitted : admits p pm w.value
  count : 1 ≤ k
  op : pm.scopePoint ≠ 0
  bp : pm.basePoint ≠ 0
  nz : nym p pm w ≠ 0
  diff : nym p pm w ≠ pm.basePoint

local notation "F" => (prepared p n hash w r)
def statement : PolynomialPseudonymPortStatement k :=
  ⟨(F).points.commitments ∘ pm.positions,nym p pm w,(F).digest,n⟩

def openings : Pseudonym.Openings BLSScalar k :=
  fun i => (w.value (p.layout.pos (pm.positions i)),r.rho (pm.positions i))

local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "G" => p.bases.pg

theorem witness {x : BLSScalar} (hw : Valid p pm w x) :
    Pseudonym.ValidWitness G (pm.native S) M :=
  ⟨⟨hw.count,pm.countBound,hw.op,hw.bp,hw.nz,hw.diff⟩,hw.admitted,
    Prod.ext rfl (Pseudonym.weighted_sum_eq_polynomial _ _)⟩

def second := ∑ i, (mask i).1 • (pm.scopeScalar ^ i.val • pm.scopePoint)
def keepMask := decide (second pm mask ≠ 0)
def address := pm.payload S (Pseudonym.representation G (pm.native S) mask)

variable (H : Hash L N D → FieldWord)
local notation "Q" => (queries p n hash cyclic w r)
local notation "Old" => (wallet p n hash cyclic w r (H ∘ Sum.inr))
local notation "Z" => (H (Sum.inl (address p n hash pm w r mask)))

def present : Out L N D k :=
  let c := scalarAnswer Z
  (⟨Old,nym p pm w,(c,Pseudonym.responseShift c M mask)⟩,
    Fin.cases Z (fun i => H (.inr (Q i))))

def run : Option (Out L N D k) :=
  if keep p w r.t r.rho && keepMask pm mask then
    some (present p n hash pm cyclic w r mask H)
  else none

local notation "Y" => (present p n hash pm cyclic w r mask H)

theorem readback {x : BLSScalar} (hw : Valid p pm w x) :
    ∀ i, H (key p n hash pm (Y).1 i) = (Y).2 i := by
  intro i
  cases i using Fin.cases with
  | zero =>
    exact congrArg (fun u => H (.inl (pm.payload S u)))
      (Pseudonym.recompute_honest G (pm.native S) M mask
        (witness p n hash pm w r hw) (scalarAnswer Z))
  | succ j =>
    have e : Replay.key p n hash Old = Q := by
      have l : Replay.key p n hash Old = readQueries p n hash Old := by
        funext i
        fin_cases i <;> rfl
      exact l.trans (Honest.readback p n hash cyclic w r _ _ _)
    exact congrArg (fun u => H (.inr u)) (congrFun e j)

theorem accepted {x : BLSScalar} (hw : Valid p pm w x)
    (go : keep p w r.t r.rho = true) (maskOk : keepMask pm mask = true) :
    Accepted p n hash pm x Y := by
  constructor
  · have eq := readback p n hash pm cyclic w r mask H hw
    exact (Replay.score p n hash x (tail Y) (H ∘ Sum.inr) (fun i => eq i.succ)).mpr
      (complete p n hash cyclic w r (H ∘ Sum.inr) x hw.original go)
  · let c := scalarAnswer Z
    let hw' := witness p n hash pm w r hw
    change (pm.fs G).accepts S (c,Pseudonym.responseShift c M mask) (bbsScalarView Z) = true
    rw [← scalarAnswer_val Z, pm.accepts]
    have first := congrArg Prod.snd (Pseudonym.recompute_honest G (pm.native S) M mask hw' c)
    change (Pseudonym.representation G (pm.native S) _ - _ • (pm.native S).target).2 = _ at first
    have V : (pm.native S).valid := hw'.1
    simp only [CompactFS.accepts,Pseudonym.fs,first,V,true_and,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨of_decide_eq_true maskOk,decide_eq_true rfl⟩

end DeviceBinding.SharpVec.WithPm.Show

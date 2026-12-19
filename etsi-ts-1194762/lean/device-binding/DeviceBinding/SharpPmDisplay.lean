-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmHonest
import DeviceBinding.PmLastPrivacy
import DeviceBinding.SharpVecPrior

/-! A single presentation on the sum of two address spaces. The two
tables are exactly the left and right restrictions of this common cache.
A failed PM mask retains every write from the first three lookups. -/

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open DatePm
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)
local notation "G" => p.bases.pg
local notation "F" => (prepared p n hash w r)
local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "Y" => Privacy.Observation L N D
abbrev Record (L N D k : ℕ) := Privacy.Observation L N D × Last.Result k
local notation "Z" => Record L N D k
def cache (z : Z) : Cache (Hash L N D) FieldWord := Sum.elim z.2.2 z.1.2.2
def answerAt (z : Z) (j : Hash L N D) := (cache z j).getD 0

def release (ny : BlsG1) (z : Z) : Option (Submission L N D k) := do
  let o ← z.1.2.1
  let b ← z.2.1
  pure ⟨o,ny,b⟩

noncomputable def packet (ny : BlsG1) (z : Z) : Option (Out L N D k) :=
  (release ny z).map fun o => (o,answerAt z ∘ key p n hash pm o)

def next (y : Y) (f : ProbComp (Last.Result k)) : ProbComp Z :=
  if y.2.1.isSome then Prod.mk y <$> f else pure (y,none,τ)

noncomputable def display : ProbComp Z := do
  let t ← draws p
  let y ← readPacket p n hash cyclic w σ t
  next τ (prepared p n hash w t,y)
    (Last.real pm G (statement p n hash pm w t) τ (openings p pm w t))

def nativeAt (ny : BlsG1) (f : Front L N D) : PolynomialPseudonymPortStatement k :=
  ⟨f.points.commitments ∘ pm.positions,ny,f.digest,n⟩

noncomputable def append (ny : BlsG1)
    (block : PolynomialPseudonymPortStatement k → ProbComp (Last.Result k))
    (y : Y) : ProbComp Z :=
  next τ y (block (nativeAt n pm ny y.1))

theorem append_law
    (block : PolynomialPseudonymPortStatement k → ProbComp (Last.Result k))
    (h : ∀ t, Last.real pm G (statement p n hash pm w t) τ (openings p pm w t) =ᵈ
      block (statement p n hash pm w t)) :
    display p n hash pm cyclic w σ τ =ᵈ
      (Privacy.withFront p n hash cyclic w σ >>= append n pm τ (nym p pm w) block) := by
  simp only [display,Privacy.withFront,bind_assoc,pure_bind,append]
  refine EvalDistEq.bind_right _ fun t => EvalDistEq.bind_right _ fun y => ?_
  unfold next
  split
  · exact (h t).map _
  · exact EvalDistEq.rfl

end DeviceBinding.SharpVec.WithPm.Show

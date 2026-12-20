-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyCubicTrial
import DeviceBinding.SharpHonestSampled

/-! Fix the public rules and private input plans before issuer setup.
All may depend on the resulting public parameters. The simulator is
supplied only the public issuer point, not the sampled exponent, a plan's
private inputs, or any signing access. The observer retains the public
request, registration, prior and final cache, and the digest recomputed
from the actual commitment whenever the packet is released. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session
open Honest (Trial Table)
open Honest.Online (Plan Registration)

namespace Sampled

structure Scope where
  range : Parameters → Request
  hash : Digest
  nonce : Parameters → ProbComp PluginNonce
  prior : Parameters → Table

structure Inputs (Raw : Type) where
  raw : Parameters → Raw
  point : Parameters → BlsG1
  holder : Parameters → BLSScalar

structure Published where
  params : Parameters
  request : Request
  initial : Table
  digest : Option BindingDigest
  outcome : PublicTrial

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

def plan : Plan Raw :=
  ⟨s.range,s.hash,i.raw,i.point,i.holder,s.nonce,s.prior⟩

def good (p : Parameters) : Prop := R.Covered (plan s i) p

/-- All occupied cells at this parameter and nonce can be used as a
cover. It also suffices to cover the cells that can name the request. -/
def limited (m : ℕ) (p : Parameters) : Prop :=
  ∃ prior : PluginNonce → Finset Address,
    Covered p (s.range p) s.hash (s.nonce p) (s.prior p) prior ∧
    ∀ n ∈ support (s.nonce p), (prior n).card ≤ m

theorem empty_limit (p : Parameters) (empty : s.prior p = fun _ => none) :
    limited s 0 p := by
  refine ⟨fun _ => ∅,?_,fun _ _ => le_rfl⟩
  intro n _
  apply covers_all
  rw [empty]
  intro a ha
  cases ha

def publish (p : Parameters) (z : PublicTrial) : Published :=
  let digest := do
    let n ← z.1
    let packet ← z.2.1.1
    pure (s.hash p (s.range p) n packet.points.commitment)
  ⟨p,s.range p,s.prior p,digest,z⟩

def fromTrial (k : BLSScalarˣ) (z : Trial Raw) : Published :=
  let p := R.parameters k
  publish s p (view p (s.range p) s.hash k z)

def fromClient (z : BLSScalarˣ × Honest.Online.Visible × Honest.Online.Log Raw) : Published :=
  fromTrial s R z.1 (Honest.Online.attach z.2)

variable [DecidableEq Address]

/-- An actual online client, with issuer-only data erased at the end. -/
noncomputable def real : ProbComp Published :=
  fromClient s R <$> R.sampled (R.holderClient (plan s i))

noncomputable def realAt (k : BLSScalarˣ) : ProbComp Published :=
  fromTrial s R k <$> R.atKey (plan s i) k

theorem real_law :
    real s R i = (Honest.Online.keys >>= realAt s R i) := by
  have E := congrArg (fun q : ProbComp (BLSScalarˣ × Trial Raw) =>
    (fun z => fromTrial s R z.1 z.2) <$> q) (R.sampled_law (plan s i))
  simp only [Functor.map_map,map_bind] at E
  exact E

noncomputable def simulateAt (issuer : BlsG1) : ProbComp Published :=
  let p := R.forIssuer issuer
  publish s p <$> publicAfter p (s.range p) s.hash R.cyclic (s.nonce p) (s.prior p)

noncomputable def simulated : ProbComp Published :=
  ((fun k => (R.parameters k).issuer) <$> Honest.Online.keys) >>= simulateAt s R

theorem simulated_law :
    simulated s R =
      (Honest.Online.keys >>= fun k => simulateAt s R (R.parameters k).issuer) := by
  rw [simulated,bind_map_left]

noncomputable def rate (m : ℕ) : ℝ≥0∞ := (m : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3

theorem per_key (m : ℕ) (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (size : limited s m (R.parameters k)) :
    tv (realAt s R i k) (simulateAt s R (R.parameters k).issuer) ≤ rate m := by
  obtain ⟨v,hv⟩ := ok
  obtain ⟨prior,cover,cap⟩ := size
  let p := R.parameters k
  have h := cubic_public p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
    (i.point p) (i.holder p) v (s.nonce p) (s.prior p) prior (R.setup k) hv cover
  have K := (Independent.distance_map (publish s p) _ _).trans
    (h.trans (cubicAllowance_le _ _ cap))
  simp only [Functor.map_map] at K
  exact K

theorem per_key_two (m : ℕ) (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (ok' : good s R j (R.parameters k)) (size : limited s m (R.parameters k)) :
    tv (realAt s R i k) (realAt s R j k) ≤ rate m := by
  obtain ⟨v,hv⟩ := ok
  obtain ⟨v',hv'⟩ := ok'
  obtain ⟨prior,cover,cap⟩ := size
  let p := R.parameters k
  have h := cubic_compare p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
    (i.point p) (i.holder p) v (s.nonce p) (s.prior p) prior
    (j.raw p) (j.point p) (j.holder p) v' (R.setup k) hv hv' cover
  have K := (Independent.distance_map (publish s p) _ _).trans
    (h.trans (cubicAllowance_le _ _ cap))
  simp only [Functor.map_map] at K
  exact K

end Sampled

end DeviceBinding.SharpDate.Privacy

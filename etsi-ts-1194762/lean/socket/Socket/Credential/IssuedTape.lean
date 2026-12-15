-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.JointAttribution
import Socket.Credential.JointSetupTape

/-! # A shared setup reader in the real issuance experiment

Parameters are visible to the wallet before its first issuance request.
The local trial has access to that same issuing interface. The reader
receives the wallet state, public key, nonce, claim, common parameters,
local challenge and projected tape. It gets neither the issuer state
nor the issuance log. Reconstruction is an operation on public inputs. -/

namespace Socket.Credential.Disclosure.Abstract.Issuance.Shared

open OracleComp OracleSpec ENNReal Independent MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G Raw Context T State A B Nonce Claim : Type}
  {L N P : ℕ} {S Y : Fin (P+1) → Type} {I : Scheme F L}
  (d : Layout F R U G Raw I.Public I.Auth Context Nonce Claim L N S Y)
  (c : Commitment F R U G) (j : Machine I A B State)
  (b : Wallet Raw A B U I.Public T G Nonce Claim L N S Y)

local notation "Input" => Data I.Public U T Nonce S
local notation "Base" => I.Key × List (Record Raw L) × Input

variable {Z : Fin (P+1) → Type} (k : Ceremony U S Z)
local notation "Draw" => Parameters S × Parameters Z
local notation "Call" => (I.Key × T × List (Record Raw L)) × Nonce

abbrev TapeReader (T : Type) (Z : Fin (P+1) → Type) (i : Fin (P+1)) :=
  U → S i → Parameters Z → (pk : I.Public) → T → (n : Nonce) →
    (x : Claim) → ProbComp (Option (Evidence (d.request pk n x) R i))

abbrev TapeReaders (T : Type) (Z : Fin (P+1) → Type) := ∀ i, TapeReader d T Z i

variable (e : TapeReaders d T Z)

/-- Build a local projected tape. The challenged position receives
fresh unused coins and never a preimage of that public challenge. -/
def useTape (z : Input) (v : Parameters Z) (i : Fin (P+1)) :
    ProbComp (Option (Evidence (active d b z) R i)) := do
  let a ← k.draw i
  e i z.2.1.1 (z.2.1.2 i) (Function.update v i a) z.1 z.2.2.1 z.2.2.2 (b.after z).1

def single (i : Fin (P+1)) : LocalReader d b i := fun z => do
  let v ← k.reconstruct z.2.1.1 z.2.1.2
  useTape d b k e z v i

def after (z : Base) (v : Parameters Z) : ProbComp (Full d b) :=
  Sigma.mk z <$> packages (useTape d b k e z.2.2 v)

noncomputable def recorded : ProbComp (Full d b) := do
  let z ← original d c j b
  let v ← k.reconstruct z.2.2.2.1.1 z.2.2.2.1.2
  after d b k e z v

theorem retained :
    Sigma.fst <$> recorded d c j b k e =ᵈ original d c j b := by
  rw [recorded,map_bind]
  refine EvalDistEq.trans (my := original d c j b >>= pure) ?_ (by simp)
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [map_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (k.reconstruct z.2.2.2.1.1 z.2.2.2.1.2) (pure z))
  refine EvalDistEq.bind_right _ fun v => ?_
  simp only [after,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  exact EvalDistEq.bind_const _ _

theorem entry (z : Base) (v : Parameters Z) (i : Fin (P+1)) :
    select d b i <$> after d b k e z v =ᵈ
      Sigma.mk z <$> useTape d b k e z.2.2 v i := by
  have H := (packages_marginal (useTape d b k e z.2.2 v) i).map
    (Sigma.mk (β := fun x : Base => Option (Evidence (active d b x.2.2) R i)) z)
  rw [after,Functor.map_map]
  rw [Functor.map_map] at H
  exact H

theorem score (i : Fin (P+1)) :
    select d b i <$> recorded d c j b k e =ᵈ trial d c j b i (single d b k e i) := by
  rw [recorded,trial,map_bind]
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [single,map_bind,map_bind]
  exact EvalDistEq.bind_right _ fun v => entry d b k e z v i

noncomputable def issued (u : U) (s : Parameters S) : ProbComp Call := do
  let y ← startAt j d.policy b.before (u,s)
  let n ← d.nonce
  pure (y,n)

variable (I) in
def row (u : U) (s : Parameters S) (y : Call) : Base :=
  (y.1.1,y.1.2.2,I.pk y.1.1,(u,s),y.1.2.1,y.2)

noncomputable def evaluate (u : U) (x : Draw) : ProbComp (Full d b) := do
  let y ← issued d j b u x.1
  after d b k e (row I u x.1 y) x.2

noncomputable def auxiliary : ProbComp (Full d b) := do
  let u ← c.setup
  k.installed u >>= evaluate d j b k e u

theorem original_issued :
    original d c j b =
      (do let u ← c.setup
          let s ← packages (d.params u)
          row I u s <$> issued d j b u s) := by
  simp only [original,trace,parameters,issued,row,bind_assoc,bind_map_left,
    map_bind,map_pure,pure_bind]

theorem recorded_reconstructed (h : d.params = k.params) :
    recorded d c j b k e =ᵈ
      (do let u ← c.setup
          k.reconstructed u >>= evaluate d j b k e u) := by
  rw [recorded,original_issued,h]
  simp only [Ceremony.reconstructed,evaluate,bind_assoc,bind_map_left]
  refine EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun s => ?_
  exact EvalDistEq.bind_bind_swap (issued d j b u s) (k.reconstruct u s)
    (fun y v => after d b k e (row I u s y) v)

theorem setup_distance (h : d.params = k.params) :
    Session.tv (recorded d c j b k e) (auxiliary d c j b k e) ≤ k.fee c.setup := by
  let : MeasurableSpace (Full d b) := ⊤
  have H := Session.weighted c.setup c.setup
    (fun u => k.reconstructed u >>= evaluate d j b k e u)
    (fun u => k.installed u >>= evaluate d j b k e u)
    (fun u => Session.tv (k.reconstructed u) (k.installed u))
    (fun _ _ => Session.postprocess _ _ _)
  rw [Session.same,zero_add] at H
  change measureETVDist (recorded d c j b k e) (auxiliary d c j b k e) ≤ k.fee c.setup
  unfold measureETVDist
  rw [(recorded_reconstructed d c j b k e h).evalDist_eq]
  exact H

end Socket.Credential.Disclosure.Abstract.Issuance.Shared

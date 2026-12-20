-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowScoreGate

/-! # Bounded pre-challenge requests to a single PS holder

A round may skip the show, for example to stop early or to make
only observer queries. A skipped round and a holder refusal have
different histories. Neither observer callback receives the table. -/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Round (GT S : Type) where
  ask : S → OracleObservation.Program (Address GT) FieldWord (Option Nonce × S)
  queries : ℕ
  bound : ∀ s, IsQueryBoundP (ask s) (· matches .inr _) queries
  observe : S → Option Nonce → Option Notice → S

abbrev Plan (GT S : Type) := VectorKey → List (Round GT S)
abbrev Calls (GT S : Type) :=
  Session.History S (PTable GT) (Option Nonce) (Option (Held.Delivery GT))
abbrev Call (GT : Type) :=
  Session.Kernel (Option Nonce) (PTable GT) (Option (Held.Delivery GT))

variable {GT S : Type}

def Round.install (a : Round GT S) :
    Session.Round S (Address GT) FieldWord (Option Nonce) (Option (Held.Delivery GT)) where
  ask s _ := a.ask s
  queries := a.queries
  bound s _ := (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (a.bound s)
  observe s i z := a.observe s i (z.1.map fun y => (y.1.1,y.2))

def served (f : Nonce → PTable GT → ProbComp (Snapshot GT)) : Call GT
  | none, t => pure (none,t)
  | some i, t => (fun z => (some z.1,z.2)) <$> f i t

def reads (a : List (Round GT S)) : ℕ := (a.map Round.queries).sum

variable [DecidableEq (Address GT)]

noncomputable def play (call : Call GT) (a : List (Round GT S)) (s : S) (t : PTable GT) :
    ProbComp (Calls GT S) :=
  Session.run call ((a.map Round.install).map Session.Round.step) s t

theorem size (call : Call GT)
    (growth : ∀ i t n, CacheSize t n → ∀ z ∈ support (call i t), CacheSize z.2 (n+3))
    (a : List (Round GT S)) (s : S) (t : PTable GT) (n : ℕ) (h : CacheSize t n)
    {z} (hz : z ∈ support (play call a s t)) :
    CacheSize z.2.2 (n + reads a + 3*a.length) := by
  induction a generalizing n s t z with
  | nil =>
    simp only [play,List.map_nil,Session.run,support_pure,Set.mem_singleton_iff] at hz
    subst z
    simpa [reads] using h
  | cons x a ih =>
    simp only [play,List.map_cons,Session.run,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨q,hq,y,hy,tail,ht,rfl⟩ := hz
    have old := (Session.observer_effect x.install s t hq).2 n h
    have now := growth _ _ _ old y hy
    have endSize := ih _ _ _ now ht
    dsimp only
    rw [show reads (x :: a) = x.install.queries + reads a by simp [reads,Round.install],
      List.length_cons]
    exact endSize.mono (by omega)

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (p : Parameters) (w : HeldPs.Owner)

noncomputable def realCall : Call GT := served fun i t => Held.holder p i e t w

theorem growth (valid : (right p w.key).Valid e w)
    (i : Option Nonce) (t : PTable GT) (n : ℕ) (h : CacheSize t n)
    (z) (hz : z ∈ support (realCall e p w i t)) : CacheSize z.2 (n+3) := by
  cases i with
  | none =>
    simp only [realCall,served,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact h.mono (by omega)
  | some i =>
    simp only [realCall,served,support_map] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact (Held.state e p i t w valid hu).2.2.2 n h

theorem consistent (valid : (right p w.key).Valid e w)
    (a : List (Round GT S)) (s : S) (t : PTable GT)
    {z} (hz : z ∈ support (play (realCall e p w) a s t)) :
    Session.Follows (fun u v => OracleObservation.Extends v u) t z.1 z.2.2 := by
  refine Session.consistent (realCall e p w) ?_ (a.map Round.install) s t hz
  intro i t z hz
  cases i with
  | none =>
    simp only [realCall,served,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact fun _ _ h => h
  | some i =>
    simp only [realCall,served,support_map] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact (Held.state e p i t w valid hu).1

end DeviceBinding.HonestShows

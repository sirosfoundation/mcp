-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommonSampled
import DeviceBinding.SharpHonestTimeout

/-! Simulate only the presentation following two real signing calls.
The common history includes every draw, both replies and the successful
rows, even when either request fails. At a reached nonce, timeout is
visible separately from a wallet abort. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Capped
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Socket.Credential Socket.Credential.Session
open Privacy.Sampled (Scope Inputs good)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

abbrev Output := Option (PluginNonce × Option Privacy.Full)
abbrev Shown (Raw : Type) := Evidence Raw × Output

variable {Raw : Type}

def embed (z : View Raw) : Shown Raw :=
  (z.1,z.2.map fun a => (a.1,some a.2))

private theorem mix {A B : Type} (src : ProbComp A) (f g : A → ProbComp B)
    (ε : ℝ≥0∞) (bound : ∀ a ∈ support src, tv (f a) (g a) ≤ ε) :
    tv (src >>= f) (src >>= g) ≤ ε := by
  refine (weighted _ _ _ _ (fun _ => ε) bound).trans ?_
  rw [same,zero_add]
  exact average_le _ _ fun _ _ => le_rfl

section Fixed

variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table)
    (K : Privacy.Timeout.Kernel) (t : ℕ)

/-- The only input from issuance to this public program is whether
both requests succeeded. The public nonce survives a timeout. -/
noncomputable def after (proceed : Bool) : ProbComp Output :=
  if proceed then do
    let n ← nonce
    (fun z => some (n,z)) <$> K t p d n hash cyclic initial
  else pure none

def enabled (r : Replies) : Bool := r.1.isSome && r.2.isSome

noncomputable def publishSim (z : Replies × Ledger Raw) : ProbComp (Shown Raw) :=
  Prod.mk (evidence p d x policy initial z.1 z.2) <$>
    after p d hash cyclic nonce initial K t (enabled z.1)

/-- The original public two-request program, with the original signer.
Only the final observation is attached to its returned state. -/
noncomputable def issued : ProbComp (Shown Raw) :=
  (simulateQ (signer p x policy) (requests i j)).run [] >>=
    publishSim p d hash cyclic x policy nonce initial K t

noncomputable def pair (e f : BLSScalar) : ProbComp (Shown Raw) :=
  publishSim p d hash cyclic x policy nonce initial K t
    (receipts p x policy i j e f,ledger i j e f)

local notation "Sim" => pair p d hash cyclic x policy i j nonce initial K t
local notation "Run" => issued p d hash cyclic x policy i j nonce initial K t
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point

theorem issued_law : Run = (do
    let e ← $ᵗ BLSScalar
    let f ← $ᵗ BLSScalar
    Sim e f) := by
  rw [issued,requests_law]
  simp only [bind_assoc,pure_bind]
  rfl

theorem no_show (e f : BLSScalar) (miss : I e = none ∨ J f = none) :
    Sim e f = pure (evidence p d x policy initial
      (receipts p x policy i j e f) (ledger i j e f),none) := by
  have stop : enabled (receipts p x policy i j e f) = false := by
    rcases miss with left | right
    · simp [enabled,receipts,reply,entry,Holder.ask,left]
    · simp [enabled,receipts,reply,entry,Holder.ask,right]
  simp only [pair,publishSim,stop,after,Bool.false_eq_true,ite_false,map_pure]

variable [DecidableEq Address] (side : Bool) (ε : ℝ≥0∞)

def Fits : Prop :=
  ∀ n ∈ support nonce, ∀ w, Ready p d w x →
    tv (some <$> Privacy.observed p d n hash cyclic w x initial)
      (K t p d n hash cyclic initial) ≤ ε

theorem pair_bound (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j)
    (close : Fits p d hash cyclic x nonce initial K t ε) (e f : BLSScalar) :
    tv (embed <$> onCoins p d hash cyclic x policy i j nonce initial side e f)
      (Sim e f) ≤ ε := by
  by_cases stop : I e = none ∨ J f = none
  · rw [refusal p d hash cyclic x policy i j nonce initial side e f stop,
      no_show p d hash cyclic x policy i j nonce initial K t e f stop,map_pure]
    exact (same _).trans_le zero_le
  obtain ⟨ni,nj⟩ := not_or.mp stop
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ni
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp nj
  obtain ⟨_,ui,wi⟩ := row_ready p d x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := row_ready p d x policy setup j right f hb
  have ready : Ready p d (choose (signedRow i a) (signedRow j b) side) x := by
    cases side
    · exact wi
    · exact wj
  have answers : receipts p x policy i j e f = (some a.reply,some b.reply) := by
    simp [receipts,reply,entry,Holder.ask,ha,hb]
  rw [both p d hash cyclic x policy i j nonce initial side e f a b ha hb ui uj,
    map_bind,pair,publishSim]
  simp only [answers,enabled,Option.isSome_some,Bool.and_self,after,ite_true,map_bind]
  refine mix _ _ _ ε (fun n hn => ?_)
  let given := evidence p d x policy initial (some a.reply,some b.reply) (ledger i j e f)
  have h := (Independent.distance_map
    (fun z : Option Privacy.Full => (given,some (n,z))) _ _).trans (close n hn _ ready)
  simp only [Functor.map_map] at h ⊢
  exact h

theorem fixed_bound (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j)
    (close : Fits p d hash cyclic x nonce initial K t ε) :
    tv (embed <$> real p d hash cyclic x policy i j nonce initial side) Run ≤ ε := by
  rw [real_law,issued_law,map_bind]
  refine mix _ _ _ ε (fun e _ => ?_)
  rw [map_bind]
  exact mix _ _ _ ε fun f _ => pair_bound p d hash cyclic x policy i j nonce initial K t
    side ε setup left right close e f

end Fixed

variable (s : Scope) (R : Registration Raw) (i j : Inputs Raw) (side : Bool)
    (K : Privacy.Timeout.Kernel) (t : ℕ) (ε : ℝ≥0∞)

noncomputable def simulate : ProbComp (Shown Raw) := do
  let k ← keys
  let p := R.parameters k
  issued p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p) (holderAt j p)
    (s.nonce p) (s.prior p) K t

variable [DecidableEq Address]

theorem bound (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
    (close : ∀ k, Privacy.Timeout.CloseAt s R K t ε k) :
    tv (embed <$> Common.sampled s R i j side) (simulate s R i j K t) ≤ ε := by
  rw [sampled_law,map_bind,simulate]
  refine mix keys _ _ ε (fun k _ => ?_)
  let p := R.parameters k
  obtain ⟨left,right⟩ := admission p (R.installed k)
  exact fixed_bound p (s.range p) s.hash R.cyclic k (R.policy p)
    (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) K t side ε
    (R.setup k) left right (close k)

end DeviceBinding.SharpDate.Honest.Online.Common.Capped

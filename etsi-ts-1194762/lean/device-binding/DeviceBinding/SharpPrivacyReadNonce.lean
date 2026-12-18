-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrefixSimulation
import DeviceBinding.SharpPrivacySparse

/-! Average the actual timeout cost over the fresh 32-byte nonce.
If no previous address survives classification, a single public trial
suffices. The filter leaves the visible history and full table intact.
A surviving address need not be an actual lookup hit. -/

namespace DeviceBinding.SharpDate.Privacy.ReadList
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Sampled Honest.Online Keyed Keyed.Live _root_.DeviceBinding.SharpDate.Profile
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw I : Type} [DecidableEq Address]
variable (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i : Inputs Raw) (index : Cover.Metadata)
    (path : Lookups.ListAt) (ws : List FieldWord)

local notation "Prep" => Lookups.prepare path
local notation "S" => AfterKey.scope r Prep ws
local notation "K" => kernel index path
local notation "Books" => Supplied.replies index (listing path)
local notation "Real" => AfterKey.realView draw reg (Lookups.read path) r i

def relevant (p : Parameters) (n : PluginNonce) : Prop :=
  ∃ a ∈ path p, Cover.keep index (r.range p) n a = true

def Rare (ε : ℝ≥0∞) : Prop :=
  ∀ p, Pr{let n ← Replay.nonce32 <$> ($ᵗ Replay.Nonce32)}[relevant r index path p n] ≤ ε

theorem absent (p : Parameters) (n : PluginNonce) (σ : Honest.Table)
    (miss : ¬ relevant r index path p n) :
    Books p (r.range p) n σ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨a,ha,_⟩ := (Cover.mem_iff _ _ _).mp hv
  exact miss ⟨a,List.mem_dedup.mp (List.mem_filter.mp ha).1,(List.mem_filter.mp ha).2⟩

variable (m : ℕ) (ε : ℝ≥0∞)
    (size : ∀ p, (path p).toFinset.card ≤ m)
    (rare : Rare r index path ε)
include size rare

theorem nonce_mean (p : Parameters) (t : ℕ) :
    average ((S).nonce p) (Supplied.chargeAt S Books (t+1) p) ≤
      ε * Supplied.timeoutFee m (t+1) := by
  let count := fun n => (Books p (r.range p) n ((S).prior p)).card
  have height (n) : count n ≤ m :=
    (Cover.local_card index (r.range p) n ((S).prior p) (path p).dedup).trans (size p)
  have cold (n) (miss : ¬ relevant r index path p n) : count n = 0 := by
    unfold count
    rw [absent r index path p n _ miss,Finset.card_empty]
  rw [mul_comm]
  exact (Supplied.average_timeout ((S).nonce p) (relevant r index path p) count m
    height cold t).trans (mul_le_mul' le_rfl (rare p))

theorem nonce_price (R : Registration Raw) (t : ℕ) :
    Timeout.fee S R (Supplied.chargeAt S Books (t+1)) ≤
      ε * Supplied.timeoutFee m (t+1) := by
  unfold Timeout.fee
  refine (mul_le_of_le_one_left' tsub_le_self).trans ?_
  exact average_le _ _ fun k _ => nonce_mean r index path ws m ε size rare (R.parameters k) t

variable (sound : Cover.Sound index) (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
include sound ok

theorem nonce_step (t : ℕ) :
    tv (embed <$> (AfterKey.retain Prep ws <$> viewLaw draw reg S i))
      (AfterKey.retain Prep ws <$> Sample.Setup.joint draw reg
        (fun R => Timeout.retained S R K (t+1))) ≤ ε * Supplied.timeoutFee m (t+1) := by
  simp only [viewLaw,live,Sample.Setup.joint,map_bind]
  refine (weighted draw draw _ _ (fun _ => ε * Supplied.timeoutFee m (t+1)) ?_).trans ?_
  · intro u _
    have enum := enumerated r index path ws (reg u) m (Lookups.prepared_listed path ws) size
    have ctx := Supplied.sufficient index (listing path) S (reg u) m sound enum
    have exactPrice := (Supplied.live_exact S (reg u) i Books m (t+1) (ok u) ctx).1
    have h := (Independent.distance_map
      (fun z : Timeout.Retained => AfterKey.retain Prep ws (reg u,z)) _ _).trans
      (exactPrice.trans_le (nonce_price r index path ws m ε size rare (reg u) t))
    simp only [Functor.map_map] at h ⊢
    exact h
  · rw [same,zero_add]
    exact average_le _ _ (fun _ _ => le_rfl)

theorem nonce_live (q : ℕ) (bound : ∀ p, (path p).length ≤ q) (t : ℕ) :
    tv (embed <$> Real) (Lookups.simulate draw reg r path index (t+1)) ≤
      ε * Supplied.timeoutFee m (t+1) := by
  let : MeasurableSpace (Output Raw) := ⊤
  have law := AfterKey.real_law draw reg (Lookups.read path) (Lookups.tape q) Prep r i
    (Lookups.read_law path q bound) ok
  rw [tv,measureETVDist_congr (law.map embed)
    (Lookups.ordered draw reg r path index q bound (t+1)),map_bind]
  refine (weighted (Lookups.tape q) (Lookups.tape q) _ _
    (fun _ => ε * Supplied.timeoutFee m (t+1)) ?_).trans ?_
  · intro tape _
    exact nonce_step draw reg r i index path tape m ε size rare sound ok t
  · rw [same,zero_add]
    exact average_le _ _ (fun _ _ => le_rfl)

end DeviceBinding.SharpDate.Privacy.ReadList

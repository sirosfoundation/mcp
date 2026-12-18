-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyCover
import DeviceBinding.SharpPrivacySupplied
import DeviceBinding.SharpReplayPayload

/-! Restricting the public word set to one typed DATE request and nonce.
Core addresses already expose these fields. Publicly classified DATE
addresses require correct metadata, and unclassified ones are kept.
The result supplies the labels used by this wallet, not every reply
elsewhere in the table. The original table itself is never filtered. -/

namespace DeviceBinding.SharpDate.Privacy.Cover
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Metadata := ByteArray → Option (Request × PluginNonce)

def Sound (index : Metadata) : Prop :=
  ∀ a d n, index a = some (d,n) →
    ∃ (s : DateRangePortStatement) (t : DateRangePortFirst d.digitCount),
      a = d.payload s t ∧ n = s.nonce

theorem unclassified : Sound (fun _ => none) := by
  intro _ _ _ h
  cases h

variable (index : Metadata) (d : Request) (n : PluginNonce)

private def same (e : Request) (m : PluginNonce) : Bool :=
  decide (d.context.index = e.context.index ∧ d.context.attributeName = e.context.attributeName ∧
    d.context.params = e.context.params ∧ d.lo = e.lo ∧ d.hi = e.hi ∧ n = m)

private theorem same_self : same d n d n = true := by simp [same]

def keep : Address → Bool
  | .holder f _ => same d n f.request f.nonce
  | .validity f _ => same d n f.request f.nonce
  | .date a => match index a with
    | none => true
    | some (e,m) => same d n e m

theorem keep_date (ok : Sound index) (s : DateRangePortStatement)
    (t : DateRangePortFirst d.digitCount) (nonce : s.nonce = n) :
    keep index d n (.date (d.payload s t)) = true := by
  simp only [keep]
  cases h : index (d.payload s t) with
  | none => rfl
  | some a =>
    obtain ⟨e,m⟩ := a
    obtain ⟨s',t',eq,hm⟩ := ok _ _ _ h
    obtain ⟨rfl,rfl,_⟩ := Replay.payload_eq_iff.mp eq
    rw [hm,nonce]
    exact same_self d n

variable (p : Parameters) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (start : Honest.Table) (keys : List Address) (w : Credential) (r : Honest.Draw d)

theorem keep_queries (ok : Sound index) (i : Fin 3) :
    keep index d n (Honest.queries p d n hash cyclic w r i) = true := by
  fin_cases i
  · exact same_self d n
  · exact same_self d n
  · let f := front p d n hash (walletPoints p n w r.t r.rho)
    change keep index d n (.date (dateKey d p.pg f.dateView cyclic (w.value,r.rho) r.tape)) = true
    unfold dateKey
    exact keep_date index d n ok f.dateView _ rfl

theorem local_labels (ok : Sound index)
    (listed : ∀ j, (start j).isSome → j ∈ keys) :
    Alphabet.valid (book start (keys.filter (keep index d n)))
      (Supplied.required p d n hash cyclic start w r) := by
  have found (i : Fin 3) (v : FieldWord)
      (hit : start (Honest.queries p d n hash cyclic w r i) = some v) :
      v ∈ book start (keys.filter (keep index d n)) := by
    refine (mem_iff _ _ _).mpr ⟨_,List.mem_filter.mpr ⟨listed _ ?_,?_⟩,hit⟩
    · rw [hit]
      rfl
    · exact keep_queries index d n p hash cyclic w r ok i
  unfold Supplied.required
  split
  · exact ⟨found 0,found 1,found 2⟩
  · simp [Alphabet.valid,Alphabet.empty]

/-- No metadata or DATE parsing is required if all DATE addresses are
retained. Structural core keys from other requests can still be dropped. -/
theorem public_labels (listed : ∀ j, (start j).isSome → j ∈ keys) :
    Alphabet.valid (book start (keys.filter (keep (fun _ => none) d n)))
      (Supplied.required p d n hash cyclic start w r) :=
  local_labels _ d n p hash cyclic start keys w r unclassified listed

theorem local_card : (book start (keys.filter (keep index d n))).card ≤ keys.length :=
  (card_le start _).trans (List.length_filter_le _ _)

end DeviceBinding.SharpDate.Privacy.Cover

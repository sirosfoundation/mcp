-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyScopedCover

/-! A public word cover after the wallet's commitment has been sampled.
The request, nonce and point are read from each core front. A DATE entry
may provide public metadata justified by its actual payload. Missing
metadata always retains the cell, with no change to the original cache. -/

namespace DeviceBinding.SharpDate.Privacy.Cover.Prepared
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Metadata := ByteArray → Option (Request × DateRangePortStatement)

variable (index : Metadata) (d : Request) (n : PluginNonce)

def Sound : Prop := ∀ a e s, index a = some (e,s) →
  ∃ t : DateRangePortFirst e.digitCount, a = e.payload s t

theorem unclassified : Sound (fun _ => none) := by
  intro _ _ _ h
  cases h

def scope : Cover.Metadata :=
  fun a => (index a).map (fun z => (z.1,z.2.nonce))

theorem scope_sound (ok : Sound index) : Cover.Sound (scope index) := by
  intro a e m h
  obtain ⟨⟨q,s⟩,known,eq⟩ := Option.map_eq_some_iff.mp h
  change (q,s.nonce) = (e,m) at eq
  cases eq
  obtain ⟨t,ht⟩ := ok a _ s known
  exact ⟨s,t,ht,rfl⟩

def point : Address → Option BlsG1
  | .holder f _ => some f.points.commitment
  | .validity f _ => some f.points.commitment
  | .date a => (index a).map (fun z => z.2.commitment)

def possible (C : BlsG1) (j : Address) : Bool :=
  match point index j with
  | none => true
  | some J => decide (J = C)

theorem possible_date (ok : Sound index) (s : DateRangePortStatement)
    (t : DateRangePortFirst d.digitCount) :
    possible index s.commitment (.date (d.payload s t)) = true := by
  simp only [possible,point]
  cases h : index (d.payload s t) with
  | none => rfl
  | some a =>
    obtain ⟨e,u⟩ := a
    obtain ⟨t',ht⟩ := ok _ _ _ h
    obtain ⟨rfl,rfl,_⟩ := Replay.payload_eq_iff.mp ht
    simp

variable (p : Parameters) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (start : Honest.Table) (keys : List Address) (C : BlsG1)

def relevant : List Address := keys.filter (Cover.keep (scope index) d n)

def book : Finset FieldWord :=
  Cover.book start ((relevant index d n keys).filter (possible index C))

theorem possible_query (ok : Sound index) (w : Credential) (r : Honest.Draw d)
    (same : (walletPoints p n w r.t r.rho).commitment = C) (i : Fin 3) :
    possible index C (Honest.queries p d n hash cyclic w r i) = true := by
  subst C
  have yes : decide ((walletPoints p n w r.t r.rho).commitment =
    (walletPoints p n w r.t r.rho).commitment) = true := decide_eq_true rfl
  fin_cases i
  · exact yes
  · exact yes
  · let f := front p d n hash (walletPoints p n w r.t r.rho)
    change possible index f.dateView.commitment
      (.date (dateKey d p.pg f.dateView cyclic (w.value,r.rho) r.tape)) = true
    unfold dateKey
    exact possible_date index d ok f.dateView _

/-- Only the already sampled public commitment selects the word set.
The quantifiers cover every hidden credential and every compatible tape. -/
theorem fits (ok : Sound index) (listed : ∀ j, (start j).isSome → j ∈ keys) :
    ∀ (w : Credential) (r : Honest.Draw d), (walletPoints p n w r.t r.rho).commitment = C →
      Alphabet.valid (book index d n start keys C)
        (Supplied.required p d n hash cyclic start w r) := by
  intro w r same
  have found (i : Fin 3) (v : FieldWord)
      (hit : start (Honest.queries p d n hash cyclic w r i) = some v) :
      v ∈ book index d n start keys C := by
    refine (Cover.mem_iff _ _ _).mpr ⟨_,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨listed _ ?_,?_⟩,?_⟩,hit⟩
    · rw [hit]
      rfl
    · exact Cover.keep_queries _ d n p hash cyclic w r (scope_sound index ok) i
    · exact possible_query index d n p hash cyclic C ok w r same i
  unfold Supplied.required
  split
  · exact ⟨found 0,found 1,found 2⟩
  · simp [Alphabet.valid,Alphabet.empty]

theorem card_le :
    (book index d n start keys C).card ≤ (relevant index d n keys).length :=
  (Cover.card_le _ _).trans (List.length_filter_le _ _)

end DeviceBinding.SharpDate.Privacy.Cover.Prepared

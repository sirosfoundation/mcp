-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyEligible
import DeviceBinding.SharpPrivacyScopedCover

/-! A finite book for one public request and nonce. The list can cover
only occupied cells passing the public filter. Neither remote cells nor
unclassified DATE cells are thrown out of the original cache. A list
covering the whole table also suffices without metadata. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace Supplied

open Alphabet (Labels Words)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (start : Table) (book : Finset FieldWord)


namespace Scoped

variable (index : Cover.Metadata) (keys : List Address)

local notation "Book" => Cover.book start (keys.filter (Cover.keep index d n))

/-- Supply every occupied row that passes the public filter. No
condition on the number, replies or addresses of other rows. -/
def Listed : Prop :=
  ∀ j, (start j).isSome → Cover.keep index d n j = true → j ∈ keys

theorem selected (sound : Cover.Sound index) (listed : Listed d n start index keys) :
    Eligible p d n hash cyclic start Book := by
  intro w r
  have found (i : Fin 3) (v : FieldWord)
      (hit : start (Honest.queries p d n hash cyclic w r i) = some v) :
      v ∈ Book := by
    have right := Cover.keep_queries index d n p hash cyclic w r sound i
    exact (Cover.mem_iff _ _ _).mpr ⟨_,List.mem_filter.mpr
      ⟨listed _ (by rw [hit]; rfl) right,right⟩,hit⟩
  unfold required
  split
  · exact ⟨found 0,found 1,found 2⟩
  · simp [Alphabet.valid,Alphabet.empty]

theorem filtered (sound : Cover.Sound index)
    (listed : ∀ j, (start j).isSome → j ∈ keys) :
    Eligible p d n hash cyclic start Book :=
  fun w r => Cover.local_labels index d n p hash cyclic start keys w r sound listed

theorem public_book (listed : ∀ j, (start j).isSome → j ∈ keys) :
    Eligible p d n hash cyclic start
      (Cover.book start (keys.filter (Cover.keep (fun _ => none) d n))) :=
  fun w r => Cover.public_labels d n p hash cyclic start keys w r listed

variable [DecidableEq Address] (w : Credential) (x : BLSScalar)

local notation "Try" => attempt p d n hash cyclic start Book
local notation "Real" => observed p d n hash cyclic w x start

/-- Only the number of distinct replies in the filtered list appears
in the rate. The genuine wallet rejection is retained. -/
theorem filtered_trial (ok : Honest.Ready p d w x)
    (sound : Cover.Sound index) (listed : Listed d n start index keys) :
    Pr{let z ← Try}[z ≠ none] = Alphabet.price Book ∧
    ∀ E : Option Full → Prop, ¬ E none →
      Pr{let z ← Try}[E z] = Alphabet.price Book * Pr{let z ← Real}[E (some z)] := by
  have cover := selected p d n hash cyclic start index keys sound listed
  exact ⟨acceptance p d n hash cyclic start Book w x ok cover,
    event p d n hash cyclic start Book w x ok cover⟩

end Scoped
end Supplied

end DeviceBinding.SharpDate.Privacy

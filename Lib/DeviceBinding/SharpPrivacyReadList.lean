-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyList
import DeviceBinding.SharpPrivacyPublicInput
import DeviceBinding.SharpPrefixReads

/-! A public list of prior lookups supplies the reply cover at the
installed parameters. Deduplicate only the list used for enumeration.
Keep every returned word, including repeated replies, and the full
cache in the comparison. The auxiliary tape here is fixed. -/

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

def listing : Supplied.Listing := fun p _ _ _ => (path p).dedup

noncomputable def kernel : Timeout.Kernel :=
  Supplied.kernel (Supplied.replies index (listing path))

local notation "Prep" => Lookups.prepare path
local notation "S" => AfterKey.scope r Prep ws
local notation "K" => kernel index path

theorem enumerated (R : Registration Raw) (m : ℕ)
    (listed : ∀ p a, ((Prep ws p).2 a).isSome → a ∈ path p)
    (size : ∀ p, (path p).toFinset.card ≤ m) :
    Supplied.Enumerated index (listing path) S R m := by
  intro p _ n _
  refine ⟨fun a ha _ => List.mem_dedup.mpr (listed p a ha),?_⟩
  exact (Cover.local_card index (r.range p) n (Prep ws p).2 (path p).dedup).trans (size p)

abbrev Output (Raw : Type) := AfterKey.Data (BLSScalar × Option Published) Raw (List FieldWord)

def embed (z : AfterKey.Data (BLSScalar × Published) Raw (List FieldWord)) : Output Raw :=
  (z.1,z.2.1,Timeout.includeReal z.2.2)

theorem at_key (R : Registration Raw) (k : BLSScalarˣ) (t : ℕ) :
    Timeout.atIssuer (Prefix.scope r (Prep ws (R.parameters k)).2) K t
      (R.parameters k) R.cyclic =
    Timeout.atIssuer S K t (R.parameters k) R.cyclic :=
  PublicInput.capped_eq (Prefix.scope r (Prep ws (R.parameters k)).2) S R R K t
    (R.parameters k).issuer (R.parameters k).issuer ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem one_step (m t : ℕ)
    (sound : Cover.Sound index)
    (listed : ∀ p a, ((Prep ws p).2 a).isSome → a ∈ path p)
    (size : ∀ p, (path p).toFinset.card ≤ m)
    (ok : admitted reg S i) :
    tv (embed <$> (AfterKey.retain Prep ws <$> viewLaw draw reg S i))
      (AfterKey.retain Prep ws <$> Sample.Setup.joint draw reg
        (fun R => Timeout.retained S R K t)) ≤ Supplied.timeoutFee m t := by
  simp only [viewLaw,live,Sample.Setup.joint,map_bind]
  refine (weighted draw draw _ _ (fun _ => Supplied.timeoutFee m t) ?_).trans ?_
  · intro u _
    have h := (Independent.distance_map
      (fun z : Timeout.Retained => AfterKey.retain Prep ws (reg u,z)) _ _).trans
      (Supplied.one_show index (listing path) S (reg u) m i sound
        (enumerated r index path ws (reg u) m listed size) (ok u) t).1
    simp only [Functor.map_map] at h ⊢
    exact h
  · rw [same,zero_add]
    exact average_le _ _ (fun _ _ => le_rfl)

end DeviceBinding.SharpDate.Privacy.ReadList

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyReadList
import DeviceBinding.SharpReplayReadList
import DeviceBinding.SharpPrefixTape
import DeviceBinding.SharpPrivacyIssued

/-! Two genuine signing attempts and one presentation after public
lookups at the installed issuer. The simulator receives the public
context, the prior cache and the decision whether both requests
succeeded. The issuer and both attempts remain in the outer experiment.
Only the number of distinct prior addresses enters the trial cap. -/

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
    (r : Rules) (i j : Inputs Raw) (index : Cover.Metadata)
    (path : Lookups.ListAt)

local notation "K" => kernel index path
local notation "U" => Prefix.scope r
local notation "Reads" => Lookups.read path

abbrev Issued (Raw : Type) := AfterKey.Data (Common.Capped.Shown Raw) Raw (List FieldWord)

def keepBoth (z : AfterKey.Data (Common.View Raw) Raw (List FieldWord)) : Issued Raw :=
  (z.1,z.2.1,z.2.2.1,Common.Capped.embed z.2.2.2)

/-- The signer issues the two requests in order. Only the last
presentation stage is simulated. There is no presenter selector. -/
noncomputable def common (t : ℕ) : ProbComp (Issued Raw) :=
  AfterKey.after draw reg Reads fun R k prior =>
    let p := R.parameters k
    Common.Capped.issued p (r.range p) r.hash R.cyclic k (R.policy p)
      (Common.holderAt i p) (Common.holderAt j p)
      ((U prior).nonce p) prior K t

omit [DecidableEq Address] in
private theorem mix {A B : Type} (src : ProbComp A) (f g : A → ProbComp B)
    (ε : ℝ≥0∞) (bound : ∀ a ∈ support src, tv (f a) (g a) ≤ ε) :
    tv (src >>= f) (src >>= g) ≤ ε := by
  refine (weighted _ _ _ _ (fun _ => ε) bound).trans ?_
  rw [same,zero_add]
  exact average_le _ _ fun _ _ => le_rfl

theorem on_read (p : Parameters) (a : List FieldWord × Honest.Table)
    (ha : a ∈ support (Reads p)) : ∃ ws, Lookups.prepare path ws p = a := by
  have E := Lookups.fill_law (path p) (fun _ => none) (path p).length le_rfl
  rw [Lookups.read,support_eq_of_evalDistEq E,support_map] at ha
  obtain ⟨ws,_,eq⟩ := ha
  exact ⟨ws,eq⟩

variable (m : ℕ) (sound : Cover.Sound index)
    (size : ∀ p, (path p).toFinset.card ≤ m)
    (left : admitted reg (Prefix.scope r (fun _ => none)) i) (right : admitted reg (Prefix.scope r (fun _ => none)) j)

include sound size left right

theorem common_bound (t : ℕ) (side : Bool) :
    tv (keepBoth <$> AfterKey.both draw reg Reads r i j side)
      (common draw reg r i j index path t) ≤ Supplied.timeoutFee m t := by
  simp only [AfterKey.both,AfterKey.after,common,map_bind]
  refine mix draw _ _ _ (fun u _ => ?_)
  refine mix Honest.Online.keys _ _ _ (fun k _ => ?_)
  let R := reg u
  let p := R.parameters k
  refine mix (Reads p) _ _ _ (fun a ha => ?_)
  obtain ⟨ws,rfl⟩ := on_read path p a ha
  let S := AfterKey.scope r (Lookups.prepare path) ws
  let z := Lookups.prepare path ws p
  have enum := enumerated r index path ws R m (Lookups.prepared_listed path ws) size
  have ctx := Supplied.sufficient index (listing path) S R m sound enum
  have close := Supplied.close S R (Supplied.replies index (listing path)) m t ctx k
  have eq := Common.Capped.fixed_bound p (r.range p) r.hash R.cyclic k (R.policy p)
    (Common.holderAt i p) (Common.holderAt j p) ((U z.2).nonce p) z.2 K t side
    (Supplied.timeoutFee m t) (R.setup k) (left u p (R.installed k))
      (right u p (R.installed k)) close
  have h := (Independent.distance_map
    (fun y : Common.Capped.Shown Raw => (z,R,k,y)) _ _).trans eq
  simp only [Functor.map_map] at h ⊢
  exact h

theorem common_dyadic (k : ℕ) :
    (AfterKey.both draw reg Reads r i j false =ᵈ AfterKey.both draw reg Reads r i j true) ∧
    ∀ side, tv (keepBoth <$> AfterKey.both draw reg Reads r i j side)
      (common draw reg r i j index path ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ := by
  refine ⟨AfterKey.issuer_equal draw reg Reads r i j left right,fun side => ?_⟩
  exact (common_bound draw reg r i j index path m sound size left right _ side).trans
    (Supplied.timeout_dyadic m k)

end DeviceBinding.SharpDate.Privacy.ReadList

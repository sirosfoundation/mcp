-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayOrigin
import DeviceBinding.SharpReplayWallet
import DeviceBinding.SharpReplaySupport

/-! On a fixed wallet tape every returned sibling is an honest answer
on that very same tape. Grouping the three changed words in one vector
is just a convenient way of selecting the corresponding proof fields.
No joint second rerun or independent sampling of those words is assumed. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (σ : Table)

local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "T" => trial p d n hash σ P 3
local notation "R" => full p d n hash σ P 3

theorem fixed_original {z} (hz : z ∈ support R) :
    ∃ a : Words, z.1.1.1 = (A a,a) := by
  have law := original_law p d n hash σ P 3 (three_budget p d n hash cyclic w r)
  have he : z.1.1.1 ∈ support (original p d n hash σ P) := by
    rw [← support_eq_of_evalDistEq law,trial,Functor.map_map,support_map]
    exact ⟨z,hz,rfl⟩
  rw [three_law,mem_support_bind_iff] at he
  obtain ⟨a,_,ha⟩ := he
  rw [support_pure,Set.mem_singleton_iff] at ha
  exact ⟨a.1,ha⟩

theorem fixed_sibling {z} (hz : z ∈ support R)
    {o : Decor} {π : ∀ i, Proofs i} (pairs : z.1.2 = some (o,π)) (i : Fin 3) :
    ∃ a : Words, π i = (V).proof i (A a,a) := by
  obtain ⟨y,hy,eq⟩ := sibling_supported (V) slots (3+3)
    (simulateQ (cacheFirst σ) (augmented p d n hash P)) hz pairs i
  obtain ⟨a,ha⟩ := fixed_original p d n hash cyclic w r σ hy
  exact ⟨a,by rw [eq,ha]⟩

theorem same_tape {z} (hz : z ∈ support T) {s} (got : z.1.2 = some s) :
    Native p d n hash z.1.1.1 s ∧
    ∃ a b : Words, z.1.1 = (A a,a) ∧ s.holder = (A b).holder ∧
      s.validity = (A b).validity ∧ s.date = (A b).date ∧
      front p d n hash (A b).points = front p d n hash z.1.1.1.points := by
  refine ⟨supported p d n hash σ P 3 hz got,?_⟩
  rw [trial,support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  change u.1.2.map (fun v => siblings v.2) = some s at got
  obtain ⟨⟨o,π⟩,hp,rfl⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨a,ha⟩ := fixed_original p d n hash cyclic w r σ hu
  obtain ⟨x,hx⟩ := fixed_sibling p d n hash cyclic w r σ hu hp 0
  obtain ⟨y,hy⟩ := fixed_sibling p d n hash cyclic w r σ hu hp 1
  obtain ⟨v,hv⟩ := fixed_sibling p d n hash cyclic w r σ hu hp 2
  let b : Words := ![x 0,y 1,v 2]
  refine ⟨a,b,ha,?_,?_,?_,?_⟩
  · exact congrArg Prod.fst hx
  · exact congrArg Prod.fst hy
  · exact congrArg Prod.fst hv
  · exact congrArg (fun z : Decor => front p d n hash z.1.points) ha.symm

end DeviceBinding.SharpDate.Replay

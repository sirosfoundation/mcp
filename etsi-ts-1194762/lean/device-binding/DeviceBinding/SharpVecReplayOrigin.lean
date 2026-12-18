-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayOrigin
import DeviceBinding.SharpVecReplayWallet
import DeviceBinding.SharpVecReplayBudget

/-! On a fixed wallet tape every returned sibling is an honest answer
on that very same tape. Grouping the three changed words in one vector
is just a convenient way of selecting the corresponding proof fields.
No joint second rerun or independent sampling of those words is assumed. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Honest.Draw p) [DecidableEq (Address L N D)] (σ : Table L N D)

local notation "A" => respond p n hash cyclic w r
local notation "P" => threeCalls p n hash cyclic w r
local notation "V" => setting p n hash
local notation "T" => trial p n hash σ P 3
local notation "R" => full p n hash σ P 3

theorem fixed_original {z} (hz : z ∈ support R) :
    ∃ a : Words, z.1.1.1 = (A a,a) := by
  have law := original_law p n hash σ P 3 (three_budget p n hash cyclic w r)
  have he : z.1.1.1 ∈ support (original p n hash σ P) := by
    rw [← support_eq_of_evalDistEq law,trial,Functor.map_map,support_map]
    exact ⟨z,hz,rfl⟩
  rw [three_law,mem_support_bind_iff] at he
  obtain ⟨a,_,ha⟩ := he
  rw [support_pure,Set.mem_singleton_iff] at ha
  exact ⟨a.1,ha⟩

theorem fixed_sibling {z} (hz : z ∈ support R)
    {o : Decor L N D} {π : ∀ i, Proofs L N i} (pairs : z.1.2 = some (o,π)) (i : Fin 3) :
    ∃ a : Words, π i = (V).proof i (A a,a) := by
  obtain ⟨y,hy,eq⟩ := SharpDate.Replay.sibling_supported (V) slots (3+3)
    (simulateQ (cacheFirst σ) (augmented p n hash P)) hz pairs i
  obtain ⟨a,ha⟩ := fixed_original p n hash cyclic w r σ hy
  exact ⟨a,by rw [eq,ha]⟩

theorem same_tape {z} (hz : z ∈ support T) {s} (got : z.1.2 = some s) :
    Native p n hash z.1.1.1 s ∧
    ∃ a b : Words, z.1.1 = (A a,a) ∧ s.holder = (A b).holder ∧
      s.validity = (A b).validity ∧ s.date = (A b).date ∧
      front p n hash (A b).points (A b).disclosed = front p n hash z.1.1.1.points z.1.1.1.disclosed := by
  refine ⟨supported p n hash σ P 3 hz got,?_⟩
  rw [trial,support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  change u.1.2.map (fun v => siblings v.2) = some s at got
  obtain ⟨⟨o,π⟩,hp,rfl⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨a,ha⟩ := fixed_original p n hash cyclic w r σ hu
  obtain ⟨x,hx⟩ := fixed_sibling p n hash cyclic w r σ hu hp 0
  obtain ⟨y,hy⟩ := fixed_sibling p n hash cyclic w r σ hu hp 1
  obtain ⟨v,hv⟩ := fixed_sibling p n hash cyclic w r σ hu hp 2
  let b : Words := ![x 0,y 1,v 2]
  refine ⟨a,b,ha,?_,?_,?_,?_⟩
  · exact congrArg Prod.fst hx
  · exact congrArg Prod.fst hy
  · exact congrArg Prod.fst hv
  · exact congrArg (fun z : Decor L N D => front p n hash z.1.points z.1.disclosed) ha.symm

open Socket.FirstAccepting.RunLimit

/-- An actually returned triple survives the projection without
changing the packet, its verifier words, or the execution count. -/
theorem capped_return {t : ℕ} {z}
    (hz : z ∈ support (cappedTrial p n hash σ P 3 t))
    {s} (got : z.1.2 = some s) : z ∈ support T := by
  rw [support_eq_of_evalDistEq (capped_law p n hash σ P 3 t),support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  unfold keepOriginal at got ⊢
  split
  next h => simp [h] at got
  next => exact hy

end DeviceBinding.SharpVec.Replay

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayReadTwice
import DeviceBinding.SharpReplayNonce

/-! A public list can name the actual tagged reads individually.
The submitted packets need not accept. Count distinct prior nonces
for nonce coverage, separately from calls and distinct cache cells. -/

namespace DeviceBinding.SharpDate.Profile.Lookups
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Honest.Online Privacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

namespace Named

abbrev History := Parameters → List (Replay.Nonce32 × Packet × Fin 3)

variable (r : Rules) (history : History)

def path : ListAt := fun p => (history p).map (fun row =>
  Replay.key p (r.range p) (Replay.nonce32 row.1) r.hash row.2.1 row.2.2)

def nonces (p : Parameters) : Finset Replay.Nonce32 :=
  ((history p).map Prod.fst).toFinset

/-- Exact scope, including lists with repeated roles or multiple
different packets under a common nonce. -/
theorem scope_iff (p : Parameters) (n : Replay.Nonce32) :
    n ∈ nonces history p ↔
      ∃ o j, Replay.key p (r.range p) (Replay.nonce32 n) r.hash o j ∈ path r history p := by
  rw [nonces,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨old,o,j⟩,mem,e⟩
    change old = n at e
    subst old
    exact ⟨o,j,List.mem_map.mpr ⟨(n,o,j),mem,rfl⟩⟩
  · rintro ⟨o,j,hit⟩
    obtain ⟨⟨old,u,i⟩,mem,e⟩ := List.mem_map.mp hit
    exact ⟨(old,u,i),mem,Replay.nonce_inj
      (Replay.one_nonce p (r.range p) r.hash _ _ u o i j e)⟩

theorem cover (m : ℕ) (bound : ∀ p, (nonces history p).card ≤ m) :
    ∀ p, ∃ ns : Finset Replay.Nonce32, ns.card ≤ m ∧ ∀ n o j,
      Replay.key p (r.range p) (Replay.nonce32 n) r.hash o j ∈ path r history p → n ∈ ns :=
  fun p => ⟨nonces history p,bound p,fun n o j h => (scope_iff r history p n).mpr ⟨o,j,h⟩⟩

end Named

namespace Trio

variable (r : Rules) (old : Replay.Nonce32) (P : Parameters → Packet)

def history : Named.History := fun p => [(old,P p,0),(old,P p,1),(old,P p,2)]

def path : ListAt := Named.path r (history old P)

local notation "L" => path r old P

theorem length (p : Parameters) : (L p).length = 3 := rfl

theorem distinct [DecidableEq Address] (p : Parameters) : (L p).toFinset.card = 3 := by
  have inj := Replay.key_injective p (r.range p) (Replay.nonce32 old) r.hash (P p)
  refine (List.toFinset_card_of_nodup ?_).trans (length r old P p)
  simp [path,Named.path,history,inj.eq_iff]

theorem one (p : Parameters) : Named.nonces (history old P) p = {old} := by
  simp [Named.nonces,history]

theorem cover :
    ∀ p, ∃ ns : Finset Replay.Nonce32, ns.card ≤ 1 ∧ ∀ n o j,
      Replay.key p (r.range p) (Replay.nonce32 n) r.hash o j ∈ L p → n ∈ ns :=
  Named.cover r (history old P) 1 (fun p => by rw [one,Finset.card_singleton])

end Trio

namespace Twice

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)

private theorem tagged_nonce (p : Parameters) (d : Request) (n : PluginNonce)
    (o : Packet) (j : Fin 3) (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • pg.Y1))
    (op : BLSScalar × BLSScalar) (t : Tape d)
    (h : Replay.key p d n hash o j = Address.date (dateKey d pg s cyclic op t)) :
    n = s.nonce := by
  fin_cases j
  · cases h
  · cases h
  · exact congrArg DateRangePortStatement.nonce (d.payload_inj (Address.date.inj h)).1

private theorem nonce (p : Parameters) (n : Replay.Nonce32) (o : Packet) (j : Fin 3)
    (h : Replay.key p Fixture.request (Replay.nonce32 n) hash o j = IssuerRow.addr b hash old p) :
    n = old := by
  rw [IssuerRow.tagged] at h
  exact Replay.nonce_inj (tagged_nonce hash p Fixture.request (Replay.nonce32 n)
    o j (Fixture.gens b) ⟨Fixture.common b,hash p Fixture.request (Replay.nonce32 old)
      (Fixture.common b),Replay.nonce32 old⟩ b.cyclic (1,1) 0 h)

theorem cover :
    let r := Warm.rules hash
    ∀ p, ∃ ns : Finset Replay.Nonce32, ns.card ≤ 1 ∧ ∀ n o j,
      Replay.key p (r.range p) (Replay.nonce32 n) r.hash o j ∈ path b hash old p → n ∈ ns := by
  intro r p
  refine ⟨{old},(Finset.card_singleton old).le,?_⟩
  intro n o j hit
  apply Finset.mem_singleton.mpr
  apply nonce b hash old p n o j
  rcases List.mem_cons.mp hit with same | last
  · exact same
  · exact List.mem_singleton.mp last

end Twice

end DeviceBinding.SharpDate.Profile.Lookups

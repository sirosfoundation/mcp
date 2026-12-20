-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgePacket

/-! The rejection placeholder may induce three verifier lookups.
Decoding discards these on a stop and otherwise reconstructs the
wallet cache with the exact three replies used for scoring. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet)

theorem inactive (x : BLSScalar) (o : Replay.Decor) (h : ¬ live o.1) :
    ¬ Replay.Accepted p d n hash x o := by
  intro accepted
  exact h (Bool.and_eq_true_iff.mp ((Replay.decision p d n hash x o).mp accepted).1).1

theorem stop_rejected (x : BLSScalar) (words : Replay.Words) :
    ¬ Replay.Accepted p d n hash x (stop dummy,words) :=
  inactive p d n hash x _ (by simp)

variable [DecidableEq Address] (prior : Honest.Table)
local notation "D" => decode p d n hash prior
local notation "O" => Replay.original p d n hash prior

theorem retain_decode (o : Replay.Decor) (h : live o.1) :
    Honest.retain p d n hash (D o) = some o := by
  rw [decode,ite_eq_left h]
  let q := Replay.key p d n hash o.1
  have law : Honest.total (Honest.updateThree prior q o.2) ∘ q = o.2 := by
    funext j
    apply Honest.total_extends
    have inj : Function.Injective q := Replay.key_injective p d n hash o.1
    fin_cases j <;> simp [Honest.updateThree,inj.eq_iff]
  change some (o.1,Honest.total (Honest.updateThree prior q o.2) ∘ q) = some o
  rw [law]

theorem stop_original :
    D <$> O (pure (stop dummy)) =ᵈ (pure (none,prior) : ProbComp Honest.Result) := by
  simp only [Replay.original,Decoration.original,simulateQ_pure,StateT.run_pure,
    pure_bind,map_bind,map_pure,stopped]
  exact EvalDistEq.bind_const _ _

variable (rnd : Honest.Draw d)
local notation "F" => fixed p d n hash cyclic w dummy rnd
local notation "W" => Honest.readPacket p d n hash cyclic w prior rnd

theorem fixed_original :
    D <$> O F =ᵈ W := by
  by_cases go : Honest.keep p w rnd.t rnd.rho = true
  · rw [fixed,ite_eq_left go,Honest.read_original p d n hash cyclic w rnd prior go,
        Replay.three_law,map_bind,map_bind]
    apply EvalDistEq.bind_right
    intro z
    have h : live (Replay.respond p d n hash cyclic w rnd z.1) = true := go
    rw [map_pure,map_pure,decode,ite_eq_left h]
  · rw [fixed,ite_eq_right go,Honest.readPacket,ite_eq_right go]
    exact stop_original p d n hash dummy prior

theorem fixed_supported {o : Replay.Decor} (h : o ∈ support (O F)) :
    D o ∈ support W := by
  rw [← support_eq_of_evalDistEq (fixed_original p d n hash cyclic w dummy prior rnd),
    support_map]
  exact ⟨o,h,rfl⟩

end DeviceBinding.SharpDate.Bridge

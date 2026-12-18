-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeFixed
import DeviceBinding.SharpBridgeRead
import DeviceBinding.SharpBridgeView

/-! The decoder preserves keyed acceptance and accepted contact pointwise.
An arbitrary decorated input need not respect the prior answers. These
equalities alone make no claim that its reconstructed table preserves them. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (x : BLSScalar) [DecidableEq Address] (prior : Honest.Table)
local notation "D" => decode p d n hash prior

theorem accepted_decode (o : Replay.Decor) :
    Replay.Accepted p d n hash x o ↔ Honest.Accepted p d n hash x (D o) := by
  by_cases h : live o.1
  · let q := Replay.key p d n hash o.1
    have read : Honest.readQueries p d n hash o.1 = q := by
      funext i
      fin_cases i <;> rfl
    have cells (i : Fin 3) : (D o).2 (q i) = some (o.2 i) := by
      rw [decode,ite_eq_left h]
      change Honest.updateThree prior q o.2 (q i) = _
      have inj : Function.Injective q := Replay.key_injective p d n hash o.1
      fin_cases i <;> simp [Honest.updateThree,inj.eq_iff]
    have packet : (D o).1 = some o.1 := by rw [decode,ite_eq_left h]; rfl
    have test (H : Address → FieldWord) (e : Honest.Extends (D o).2 H) :=
      Replay.score p d n hash x o H (fun i => e _ _ (cells i))
    constructor
    · intro yes
      refine ⟨o.1,packet,?_,fun H e => (test H e).mp yes⟩
      rw [read]
      exact fun i => ⟨_,cells i⟩
    · rintro ⟨a,ha,_,ok⟩
      have eq := Option.some.inj (ha.symm.trans packet)
      subst a
      have e := Honest.total_extends (D o).2
      exact (test _ e).mpr (ok _ e)
  · rw [iff_false_intro (inactive p d n hash x o h), decode,ite_eq_right h]
    simp [Honest.Accepted]

theorem contact_decode (o : Replay.Decor) :
    (Replay.Accepted p d n hash x o ∧ ¬ Replay.Fresh p d n hash prior o.1) ↔
      (Honest.Accepted p d n hash x (D o) ∧ readContact p d hash prior (some n) (D o)) := by
  rw [← accepted_decode p d n hash x prior o]
  have keep (ok : Replay.Accepted p d n hash x o) :
      Honest.retain p d n hash (D o) = some o :=
    retain_decode p d n hash prior o (by
      by_contra no
      exact inactive p d n hash x o no ok)
  constructor
  · rintro ⟨ok,hit⟩
    exact ⟨ok,n,o,rfl,keep ok,hit⟩
  · rintro ⟨ok,m,y,e,ret,hit⟩
    have eq := Option.some.inj e
    subst m
    have same := Option.some.inj (ret.symm.trans (keep ok))
    subst y
    exact ⟨ok,hit⟩

theorem stop_not_accepted (dummy : Packet) {o : Replay.Decor}
    (ho : o ∈ support (Replay.original p d n hash prior (pure (stop dummy)))) :
    ¬ Replay.Accepted p d n hash x o := by
  have dis : D o ∈ support (D <$> Replay.original p d n hash prior (pure (stop dummy))) := by
    rw [support_map]
    exact ⟨o,ho,rfl⟩
  rw [support_eq_of_evalDistEq (stop_original p d n hash dummy prior),
    support_pure,Set.mem_singleton_iff] at dis
  rw [accepted_decode p d n hash x prior o,dis]
  simp [Honest.Accepted]

end DeviceBinding.SharpDate.Bridge

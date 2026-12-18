-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayPayload

/-! Exact equality criteria for the actual typed oracle addresses. These
are identities of inputs to the logical table. Distinct inputs can have
the same reply, and the digest functions need satisfy no security law. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p q : Parameters) (d e : Request) (n m : PluginNonce) (h g : Digest) (o u : Packet)
local notation "F" => front p d n h o.points
local notation "G" => front q e m g u.points
local notation "L" => key p d n h o
local notation "R" => key q e m g u

theorem front_eq_iff :
    F = G ↔ p = q ∧ d = e ∧ n = m ∧
      h p d n o.points.commitment = g q e m u.points.commitment ∧ o.points = u.points := by
  simp only [front,Front.mk.injEq]

theorem holder_key_iff :
    L 0 = R 0 ↔ F = G ∧ holderFirst (F).statement o.holder = holderFirst (G).statement u.holder := by
  change Address.holder F _ = Address.holder G _ ↔ _
  rw [Address.holder.injEq]

theorem validity_key_iff :
    L 1 = R 1 ↔ F = G ∧ firstMessage (F).statement o.validity =
                        firstMessage (G).statement u.validity := by
  change Address.validity F _ = Address.validity G _ ↔ _
  rw [Address.validity.injEq]

theorem date_key_iff :
    L 2 = R 2 ↔ d = e ∧ (F).dateView = (G).dateView ∧
      HEq ((d.fs p.pg).firstMsg (F).dateView o.date) ((e.fs q.pg).firstMsg (G).dateView u.date) := by
  change Address.date (readKey d p.pg (F).dateView o.date) =
    Address.date (readKey e q.pg (G).dateView u.date) ↔ _
  rw [Address.date.injEq]
  exact payload_eq_iff

/-- An intersection between the two lists of three queries requires
the same tag, typed DATE request, nonce, digest and commitment. -/
theorem key_overlap {i j : Fin 3} (same : L i = R j) :
    i = j ∧ d = e ∧ n = m ∧
      h p d n o.points.commitment = g q e m u.points.commitment ∧
      o.points.commitment = u.points.commitment := by
  have step (E : F = G) :
      d = e ∧ n = m ∧ h p d n o.points.commitment = g q e m u.points.commitment ∧
      o.points.commitment = u.points.commitment :=
    ⟨congrArg Front.request E,congrArg Front.nonce E,congrArg Front.digest E,
     congrArg (fun f => f.points.commitment) E⟩
  fin_cases i <;> fin_cases j
  · exact ⟨rfl,step (Address.holder.inj same).1⟩
  · cases same
  · cases same
  · cases same
  · exact ⟨rfl,step (Address.validity.inj same).1⟩
  · cases same
  · cases same
  · cases same
  · obtain ⟨req,E,_⟩ := (date_key_iff p q d e n m h g o u).mp same
    exact ⟨rfl,req,congrArg DateRangePortStatement.nonce E,
      congrArg DateRangePortStatement.digest E,congrArg DateRangePortStatement.commitment E⟩

theorem key_separation (diff : d ≠ e ∨ n ≠ m ∨
    h p d n o.points.commitment ≠ g q e m u.points.commitment ∨
    o.points.commitment ≠ u.points.commitment) (i j : Fin 3) : L i ≠ R j := by
  intro same
  obtain ⟨_,r,s,t,v⟩ := key_overlap p q d e n m h g o u same
  rcases diff with a | b | c | f
  · exact a r
  · exact b s
  · exact c t
  · exact f v

/-- Equal triples determine the entire front and all three first
messages. The functions that computed the digest can differ elsewhere. -/
theorem keys_eq_iff :
    L = R ↔ F = G ∧
      holderFirst (F).statement o.holder = holderFirst (G).statement u.holder ∧
      firstMessage (F).statement o.validity = firstMessage (G).statement u.validity ∧
      HEq ((d.fs p.pg).firstMsg (F).dateView o.date) ((e.fs q.pg).firstMsg (G).dateView u.date) := by
  have a := holder_key_iff p q d e n m h g o u
  have b := validity_key_iff p q d e n m h g o u
  have c := date_key_iff p q d e n m h g o u
  constructor
  · intro E
    obtain ⟨fr,hf⟩ := a.mp (congrFun E 0)
    exact ⟨fr,hf,(b.mp (congrFun E 1)).2,(c.mp (congrFun E 2)).2.2⟩
  · rintro ⟨fr,hf,vf,df⟩
    funext i
    fin_cases i
    · exact a.mpr ⟨fr,hf⟩
    · exact b.mpr ⟨fr,vf⟩
    · exact c.mpr ⟨congrArg Front.request fr,congrArg Front.dateView fr,df⟩

end DeviceBinding.SharpDate.Replay

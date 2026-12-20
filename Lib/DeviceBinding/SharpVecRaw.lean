-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecExplains

namespace DeviceBinding.SharpVec.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest
variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
variable {Raw : Type} (x : BLSScalar) (policy : Policy L Raw)
    (log : List (Entry L Raw)) (r : Replay.Saved L N D)

/-- The optional raw disclosure layer checks the same ordered encoding
against the packet. Equality is tested at the logged holder and positions.
A collision is localized to a specific disclosed coordinate of that row. -/
def RawMatches (a : Entry L Raw) (raw : Fin D → Raw) : Prop :=
  a.raw ∘ p.layout.rev = raw

def Alias (a : Entry L Raw) (raw : Fin D → Raw) : Prop :=
  ∃ i, a.raw (p.layout.rev i) ≠ raw i ∧
    policy.encode (a.raw (p.layout.rev i)) = policy.encode (raw i)

theorem raw_or_alias (raw : Fin D → Raw) (wire : policy.encode ∘ raw = r.1.1.disclosed)
    (found : Delivered p n hash x policy log r) :
    ∃ s w rho a, r.2 = some s ∧ Valid p n hash r.1.1 s x w rho ∧
      Record p x policy log w a ∧
      (RawMatches p a raw ∨ Alias p policy a raw) := by
  obtain ⟨s,w,rho,a,h,_,_,ok,rec⟩ := found
  refine ⟨s,w,rho,a,h,ok,rec,?_⟩
  have eq : policy.encode ∘ a.raw ∘ p.layout.rev = policy.encode ∘ raw :=
    (congrArg (fun m => m ∘ p.layout.rev) rec.encoding).trans (ok.visible.trans wire.symm)
  by_cases same : RawMatches p a raw
  · exact Or.inl same
  · have ne : ∃ i, a.raw (p.layout.rev i) ≠ raw i := by
      by_contra! h
      exact same (funext h)
    obtain ⟨i,diff⟩ := ne
    exact .inr ⟨i,diff,congrFun eq i⟩

theorem raw_exact (raw : Fin D → Raw) (wire : policy.encode ∘ raw = r.1.1.disclosed)
    (unambiguous : ∀ a ∈ log, ∀ i, policy.encode (a.raw (p.layout.rev i)) =
      policy.encode (raw i) → a.raw (p.layout.rev i) = raw i)
    (found : Delivered p n hash x policy log r) :
    ∃ s w rho a, r.2 = some s ∧ Valid p n hash r.1.1 s x w rho ∧
      Record p x policy log w a ∧ RawMatches p a raw := by
  obtain ⟨s,w,rho,a,h,ok,rec,disj⟩ := raw_or_alias p n hash x policy log r raw wire found
  refine ⟨s,w,rho,a,h,ok,rec,?_⟩
  rcases disj with yes | ⟨i,ne,eq⟩
  · exact yes
  · exact False.elim (ne (unambiguous a rec.member i eq))

end DeviceBinding.SharpVec.Keyed

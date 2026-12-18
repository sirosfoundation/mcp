-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecRaw
import DeviceBinding.SharpVecScores

namespace DeviceBinding.SharpVec.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest
variable {L N D : ℕ} {Raw : Type}
    (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (o : Packet L N D) (s : Siblings L N)

/-- The disclosure and commitment maps are ordered injections.
A coordinate cannot be both disclosed and committed in this interface. -/
theorem selection :
    Function.Injective p.layout.rev ∧ Function.Injective p.layout.pos ∧
    ∀ i j, p.layout.rev i ≠ p.layout.pos j := by
  refine ⟨List.nodup_ofFn.mp p.layout.distinct,List.nodup_ofFn.mp p.layout.unique,?_⟩
  intro i j eq
  have a : p.layout.rev i ∈ List.ofFn p.layout.rev := List.mem_ofFn.mpr ⟨i,rfl⟩
  have b : p.layout.rev i ∈ List.ofFn p.layout.pos := List.mem_ofFn.mpr ⟨j,eq.symm⟩
  exact p.layout.disjoint a b

variable (q : Config L N D) (n' : PluginNonce) (hash' : Digest L N D) (u : Packet L N D)

/-- The two credential addresses record the full request, independently
of how the digest callback treats the selected positions. No such claim
is made for DATE, which uses its own native payload. -/
theorem same_front (h : Replay.key p n hash o 0 = Replay.key q n' hash' u 0 ∨
    Replay.key p n hash o 1 = Replay.key q n' hash' u 1) :
    p = q ∧ n = n' ∧ o.disclosed = u.disclosed ∧ o.points = u.points ∧
    hash p n o.disclosed o.points.commitments = hash' q n' u.disclosed u.points.commitments := by
  have eq : front p n hash o.points o.disclosed = front q n' hash' u.points u.disclosed := by
    rcases h with a | b
    · exact (Address.holder.inj a).1
    · exact (Address.validity.inj b).1
  exact ⟨congrArg Front.params eq,congrArg Front.nonce eq,congrArg Front.disclosed eq,
    congrArg Front.points eq,congrArg Front.digest eq⟩

variable (x : BLSScalar) (policy : Policy L Raw) (log : List (Entry L Raw))

def WrongDisplay : Prop :=
  ∀ a ∈ log, ∃ i, policy.encode (a.raw (p.layout.rev i)) ≠ o.disclosed i

theorem recorded_display (a : Entry L Raw) (w : Honest.Credential L) (rho : Fin N → BLSScalar)
    (h : Record p x policy log w a) (ok : Valid p n hash o s x w rho) (i : Fin D) :
    policy.encode (a.raw (p.layout.rev i)) = o.disclosed i :=
  (congrFun h.encoding (p.layout.rev i)).trans (congrFun ok.visible i)

theorem no_explanation (h : WrongDisplay p o policy log) :
    ¬ Supported p x policy log o := by
  rintro ⟨w,rho,a,_,row,visible,_⟩
  obtain ⟨i,ne⟩ := h a row.member
  exact ne ((congrFun row.encoding (p.layout.rev i)).trans (congrFun visible i))

/-- If another slot opens this commitment with a different value,
the two actual openings give a tested nontrivial generator relation. -/
theorem wrong_position (w : Honest.Credential L) (rho : Fin N → BLSScalar)
    (ok : Valid p n hash o s x w rho) (j : Fin N) (k : Fin L) (a : BLSScalar)
    (op : Opens p.bases.pg (o.points.commitments j) (w.value k,a)) :
    w.value (p.layout.pos j) = w.value k ∨
      PedTest p (w.value (p.layout.pos j) - w.value k,rho j - a) := by
  by_cases eq : w.value (p.layout.pos j) = w.value k
  · exact .inl eq
  have hi : Opens p.bases.pg (o.points.commitments j) (w.value (p.layout.pos j),rho j) :=
    (congrFun ok.opens j).symm
  have ne : (w.value (p.layout.pos j),rho j) ≠ (w.value k,a) :=
    fun h => eq (congrArg Prod.fst h)
  exact .inr ⟨sub_ne_zero.mpr eq,(pedRel_of_opens hi op ne).2⟩

theorem entire_record (a : Entry L Raw) (w : Honest.Credential L)
    (h : Record p x policy log w a) (k : Fin L) :
    policy.encode (a.raw k) = w.value k := congrFun h.encoding k

end DeviceBinding.SharpVec.Keyed

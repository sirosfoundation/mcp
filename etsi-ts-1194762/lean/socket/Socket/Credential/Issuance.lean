-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Interface
import Socket.Proofs.Unforge.Bad

/-! # Successful pre-nonce issuance for an arbitrary core

The two reply components are unconstrained types. A single-component
credential can use Unit for the second component. Raw records are logged
only on success. The signer always uses the sampled key's public domain. -/

open OracleComp OracleSpec
namespace Socket.Credential

variable {F Msg H Chal A B : Type} {L : ℕ} {I : Scheme F L}

structure Issuance (I : Scheme F L) (A B : Type) where
  keyGen : ProbComp I.Key
  sign : I.Key → I.Domain → (Fin L → F) → Option (A × B)

namespace Issuance
variable (J : Issuance I A B) (enc : Msg → F) (admitRaw : (Fin L → Msg) → Prop)

def issue (k : I.Key) (m : Fin L → F) := J.sign k (I.domain (I.pk k)) m

open Classical in
noncomputable def offer (k : I.Key) (M : Fin L → Msg) :=
  if admitRaw M then J.issue k (enc ∘ M) else none

def Issued (k : I.Key) (M : Fin L → Msg) : Prop :=
  admitRaw M ∧ ∃ reply, J.sign k (I.domain (I.pk k)) (enc ∘ M) = some reply

theorem offer_isSome (k : I.Key) (M : Fin L → Msg) :
    (J.offer enc admitRaw k M).isSome ↔ J.Issued enc admitRaw k M := by
  classical
  by_cases a : admitRaw M <;> simp [offer, a, issue, Issued, Option.isSome_iff_exists]

variable [DecidableEq H] [SampleableType Chal]

/-- Joint prefix invariant, including unsuccessful and duplicate requests. -/
theorem prefixInvariant (k : I.Key) {α : Type} (P : OracleComp (Phase1Spec H Chal B A Msg L) α)
    (q : ℕ) (bound : IsQueryBoundP P (· matches .inl (.inr _)) q)
    (z) (hz : z ∈ support ((simulateQ (phase1Impl (J.offer enc admitRaw k)) P).run
      ((fun _ => none), []))) :
    (∃ l : List H, l.length ≤ q ∧ ∀ h, (z.2.1 h).isSome → h ∈ l) ∧
    ∀ M ∈ z.2.2, J.Issued enc admitRaw k M := by
  obtain ⟨size, sound⟩ := phase1_inv (J.offer enc admitRaw k) P q
    ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp bound)
    _ _ [] (by simp) _ hz
  refine ⟨by simpa using size, fun M mem => (J.offer_isSome enc admitRaw k M).mp ?_⟩
  simpa using sound M mem

end Issuance
end Socket.Credential

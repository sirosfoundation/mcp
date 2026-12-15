-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Pair
import Socket.Credential.PublicWitness

/-! # Transporting actual recovery to the public relation

This implication can be applied directly to an event on one sampled run.
A valid return for that run gives the public witness computed on the same
local outputs. No second choice of log entry or resampling is needed. -/

namespace Socket.Credential
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  [Field F] [AddCommGroup G] [Module F G]

namespace Frame
variable (X : Frame I G Msg Out P)

/-- The challenger checks the credential against its log. The deterministic
assembly of the witness itself needs only the public output and local returns. -/
def PublicReturn (R : X.PublicRelation) (o : Out) (e : I.Result) (r : X.Results)
    (log : List (Fin L → Msg)) : Prop :=
  ∃ u, X.assembleWitness o e r = some u ∧ X.ExactReturns o e r u ∧ X.PublicHolds R o u ∧
    ∃ M, X.scan log u.core.values = some M ∧ M ∈ log ∧ X.admits M ∧
      u.core.values = X.enc ∘ M ∧ (∀ a ∈ X.disclosed o, M a.1 = a.2)

theorem publicOfReturned (R : X.PublicRelation) (k : I.Key) (o : Out)
    (e : I.Result) (r : X.Results) (log : List (Fin L → Msg))
    (impl : X.Implements R k) (link : ∀ M, X.admits M → X.Linked M o)
    (bound : X.BoundTo k o) (wired : X.Wired o) (shape : X.SetLayout o)
    (ret : X.Returned k o e r log) : X.PublicReturn R o e r log := by
  obtain ⟨v, M, hv, scan, mem, adm, sat, t, ht, hc, eq, _, agree, _⟩ := ret
  have same : v = t := Sum.inl.inj (hv.symm.trans ht)
  subst t
  subst e
  have domain : X.Domains o v.values := by
    rw [eq, domains_iff_linked]
    exact link M adm
  have joint := X.joint_of_aligned k o v r bound wired shape.1 hc agree domain
  obtain ⟨u, out, actual, holds⟩ := X.assemble_joint R k o v r impl bound wired shape joint
  have orig : v = u.core := Sum.inl.inj actual.1
  exact ⟨u, out, actual, holds, M, orig ▸ scan, mem, adm, orig ▸ eq, sat.1⟩

end Frame

namespace Pair
variable {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} (X : Pair I G Msg S)

/-- Specialization to the actual core and module readers. Only layouts
that pass the exterior checks need to meet the set conditions. -/
theorem publicOfReturned (R : X.frame.PublicRelation) (sound : X.Sound)
    (k : I.Key) (o : Out) (π : ∀ i, Proof i) (log : List (Fin L → Msg))
    (impl : X.frame.Implements R k) (shape : X.frame.SetLayout o)
    (ok : S.ok o = true) (key : X.frame.pkOf o = I.pk k)
    (ret : X.frame.Returned k o (X.core o (π 0)) (X.read o π) log) :
    X.frame.PublicReturn R o (X.core o (π 0)) (X.read o π) log :=
  X.frame.publicOfReturned R k o _ _ log impl (fun M a => sound.issuance M a o ok)
    ⟨key,sound.domain o ok⟩ (sound.wired o ok) shape ret

/-- All verifier entries must already bind the same request or context.
The witnesses are computed on the original output and its siblings. -/
theorem publicFromPairs {Request : Type} (binds : ∀ i, Stmt i → Request → Prop)
    (R : X.frame.PublicRelation) (sound : X.Sound)
    (k : I.Key) (n : Request) (o : Out) (π : ∀ i, Proof i)
    (log : List (Fin L → Msg)) (admitted : ∀ M ∈ log, X.frame.admits M)
    (impl : X.frame.Implements R k) (shape : X.frame.SetLayout o)
    (ok : S.ok o = true) (key : X.frame.pkOf o = I.pk k)
    (request : ∀ i, binds i (S.stmt i o) n) (pairs : CompatPairs S X.slots o π) :
    let e := X.core o (π 0)
    let r := X.read o π
    (X.frame.BoundTo k o ∧ (∀ i, binds i (S.stmt i o) n) ∧
      X.frame.PublicReturn R o e r log) ∨
    X.frame.Forgery k log e ∨ X.frame.Collision o log ∨ X.frame.Alternative k o e r := by
  rcases X.oneRecord binds sound k n o π log admitted ok key request pairs with
    ⟨bound, shared, ret⟩ | alternative
  · exact Or.inl ⟨bound, shared, X.publicOfReturned R sound k o π log impl shape ok key ret⟩
  · exact Or.inr alternative

end Pair
end Socket.Credential

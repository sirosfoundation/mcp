-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Attribution
import Socket.Proofs.Tree.Joint

/-! # The same frame for mixed pair and tree evidence

Every entry uses its own Good predicate on its own actual witness.
No probability or pair-search cost is attributed to the tree algorithm. -/

namespace Socket.Credential
open Star

structure Mixed {F : Type} {L P M : ℕ} (I : Scheme F L) (G Msg : Type)
    {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
    (S : StarSetting M Stmt Proof Commit H Chal Out) where
  frame : Frame I G Msg Out P
  layout : TreeLayout M Chal Out (P+1)
  core : Out → (layout.proof 0).Wit S → I.Result
  plugin : (p : Fin P) → Out → (layout.proof p.succ).Wit S → (frame.meaning p).Result

namespace Mixed
variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
  [Field F] [AddCommGroup G] [Module F G]
variable (X : Mixed (P := P) I G Msg S)

def read (o : Out) (π : ∀ i, (X.layout.proof i).Wit S) : X.frame.Results :=
  fun p => X.plugin p o (π p.succ)

/-- Local premises. Only the core sees the authentication test. -/
structure Sound : Prop where
  domain : ∀ o, S.ok o = true → X.frame.context o = I.domain (X.frame.pkOf o)
  wired : ∀ o, S.ok o = true → X.frame.Wired o
  core : ∀ k o π, S.ok o = true → X.frame.pkOf o = I.pk k →
    (X.layout.proof 0).Good S o π →
      X.frame.CoreHolds k o (X.core o π)
  plugins : ∀ (p : Fin P) o π, S.ok o = true →
    (X.layout.proof p.succ).Good S o π →
      (X.frame.meaning p).Holds X.frame.pg (X.frame.statement p o) (X.plugin p o π)
  issuance : ∀ M, X.frame.admits M → ∀ o, S.ok o = true → X.frame.Linked M o

/-- All conclusions refer to the same original, nonce and actual local
returns. No hypothesis asserts that an issued record satisfies it. -/
theorem oneRecord {Nonce : Type} (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (k : I.Key) (n : Nonce) (o : Out) (π : ∀ i, (X.layout.proof i).Wit S)
    (log : List (Fin L → Msg)) (admitted : ∀ M ∈ log, X.frame.admits M)
    (ok : S.ok o = true) (key : X.frame.pkOf o = I.pk k)
    (request : ∀ i, binds i (S.stmt i o) n) (pairs : ∀ i, (X.layout.proof i).Good S o (π i)) :
    let e := X.core o (π 0)
    let r := X.read o π
    (X.frame.BoundTo k o ∧ (∀ i, binds i (S.stmt i o) n) ∧ X.frame.Returned k o e r log) ∨
    X.frame.Forgery k log e ∨ X.frame.Collision o log ∨ X.frame.Alternative k o e r := by
  have b : X.frame.BoundTo k o := ⟨key,sound.domain o ok⟩
  exact Or.imp_left (fun h => ⟨b,request,h⟩)
    (X.frame.attribution k o _ (X.read o π) log admitted
      (fun M a => sound.issuance M a o ok) b (sound.wired o ok)
      (sound.core k o _ ok key (pairs 0))
      (fun p => sound.plugins p o _ ok (pairs p.succ)))

end Mixed
end Socket.Credential

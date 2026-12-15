-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Attribution
import Socket.Statements.S2Pair

/-! # Public pair adapter for an abstract credential core

The core takes the retained original and the core sibling. Each plugin
takes that same original and its own sibling. Neither takes an issuance
log or secret key. Credential verification is a challenger-side test. -/

namespace Socket.Credential
open Star

structure Pair {F : Type} {L P : ℕ} (I : Scheme F L) (G Msg : Type)
    {Stmt Proof Commit : Fin (P+1) → Type} {H Chal Out : Type}
    (S : StarSetting (P+1) Stmt Proof Commit H Chal Out) where
  frame : Frame I G Msg Out P
  slots : Fin (P+1) → PairSlot Chal
  core : Out → Proof 0 → I.Result
  plugin : (p : Fin P) → Out → Proof p.succ → (frame.meaning p).Result

namespace Pair
variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  [Field F] [AddCommGroup G] [Module F G]
variable (X : Pair I G Msg S)

def read (o : Out) (π : ∀ i, Proof i) : X.frame.Results :=
  fun p => X.plugin p o (π p.succ)

/-- Local premises. Only the core sees the authentication test. -/
structure Sound : Prop where
  domain : ∀ o, S.ok o = true → X.frame.context o = I.domain (X.frame.pkOf o)
  wired : ∀ o, S.ok o = true → X.frame.Wired o
  core : ∀ k o π, S.ok o = true → X.frame.pkOf o = I.pk k →
    CompatPair (S.fs 0) (X.slots 0) (S.stmt 0 o) (S.proof 0 o) π →
      X.frame.CoreHolds k o (X.core o π)
  plugins : ∀ (p : Fin P) o π, S.ok o = true →
    CompatPair (S.fs p.succ) (X.slots p.succ) (S.stmt p.succ o) (S.proof p.succ o) π →
      (X.frame.meaning p).Holds X.frame.pg (X.frame.statement p o) (X.plugin p o π)
  issuance : ∀ M, X.frame.admits M → ∀ o, S.ok o = true → X.frame.Linked M o

/-- All conclusions refer to the same original, nonce and actual local
returns. No hypothesis asserts that an issued record satisfies it. -/
theorem oneRecord {Nonce : Type} (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (k : I.Key) (n : Nonce) (o : Out) (π : ∀ i, Proof i)
    (log : List (Fin L → Msg)) (admitted : ∀ M ∈ log, X.frame.admits M)
    (ok : S.ok o = true) (key : X.frame.pkOf o = I.pk k)
    (request : ∀ i, binds i (S.stmt i o) n) (pairs : CompatPairs S X.slots o π) :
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

end Pair
end Socket.Credential

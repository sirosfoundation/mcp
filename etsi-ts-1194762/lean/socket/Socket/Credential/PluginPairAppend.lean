-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginPair

/-! # Giving a new plugin its own previously uncommitted signed coordinate

The credential still authenticates the same length of signed vector.
A new core verifier and reader must handle the longer commitment list.
The old local readers can be reused on projected proofs. Their actual
statements, including any digest or nonce recomputed for the new request,
must qualify for the local theorems. No bound on old prover behavior
is transferred merely because the implementation is unchanged. -/

namespace Socket.Credential.Pair

open Star

variable {F G Msg H Chal Out Packet Full : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit Stmt' Proof' Commit' : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  (X : Pair I G Msg S)
  {T : StarSetting (P+1) Stmt' Proof' Commit' H Chal Packet}

/-- Repack the previous plugins under a widened core. The fresh
coordinate is appended, so previous commitment offsets do not move. -/
structure Append (X : Pair I G Msg S)
    (T : StarSetting (P+1) Stmt' Proof' Commit' H Chal Packet) where
  project : Packet → Out
  pkOf : Packet → I.Public
  context : Packet → I.Domain
  index : Packet → Fin L
  point : Packet → G
  restrict : (Fin L → Msg) → Prop
  slot : PairSlot Chal
  core : Packet → Proof' 0 → I.Result
  sibling : (p : Fin P) → Packet → Proof' p.succ → Proof p.succ

namespace Append

variable (R : Append X T)

def rebuild : Pair I G Msg T where
  frame := {
    pg := X.frame.pg
    enc := X.frame.enc
    admits := fun M => X.frame.admits M ∧ R.restrict M
    pkOf := R.pkOf
    context := R.context
    commitments := fun o => X.frame.commitments (R.project o) ++ [R.point o]
    indices := fun o => X.frame.indices (R.project o) ++ [R.index o]
    disclosed := X.frame.disclosed ∘ R.project
    Statement := X.frame.Statement
    statement := fun p => X.frame.statement p ∘ R.project
    meaning := X.frame.meaning
    wire := fun p => X.frame.wire p ∘ R.project }
  slots := Fin.cases R.slot (fun p => X.slots p.succ)
  core := R.core
  plugin p o π := X.plugin p (R.project o) (R.sibling p o π)

local notation "Y" => R.rebuild X

def offset (o : Packet) := (X.frame.commitments (R.project o)).length

/-- Only compatibility of the projected *local* evidence is needed.
In particular, the projected old core need never verify. -/
def Transport : Prop :=
  ∀ p : Fin P, ∀ o π, T.ok o = true →
    CompatPair (T.fs p.succ) (X.slots p.succ) (T.stmt p.succ o) (T.proof p.succ o) π →
    CompatPair (S.fs p.succ) (X.slots p.succ) (S.stmt p.succ (R.project o))
      (S.proof p.succ (R.project o)) (R.sibling p o π)

variable [Field F] [AddCommGroup G] [Module F G]

/-- These three local conditions can be obtained by restriction of a
previous socket proof, or directly for the rebuilt public context. -/
structure Local : Prop where
  wired : ∀ o, T.ok o = true → X.frame.Wired (R.project o)
  issuance : ∀ M, (Y).frame.admits M → ∀ o, T.ok o = true → X.frame.Linked M (R.project o)
  plugins : ∀ p : Fin P, ∀ o π, T.ok o = true →
    CompatPair (S.fs p.succ) (X.slots p.succ) (S.stmt p.succ (R.project o))
      (S.proof p.succ (R.project o)) π →
      (X.frame.meaning p).Holds X.frame.pg (X.frame.statement p (R.project o))
        (X.plugin p (R.project o) π)

theorem inherited (prior : X.Sound) (preserve : ∀ o, T.ok o = true → S.ok (R.project o) = true) :
    R.Local X :=
  ⟨fun o h => prior.wired _ (preserve o h),
   fun M a o h => prior.issuance M a.1 _ (preserve o h),
   fun p o π h => prior.plugins p _ π (preserve o h)⟩

/-- Obligations for the longer commitment list. No new signed vector
position is created, and the added one must be hidden and unused. -/
structure Core : Prop where
  length : ∀ o, T.ok o = true → (X.frame.indices (R.project o)).length = R.offset X o
  unused : ∀ o, T.ok o = true → R.index o ∉ X.frame.indices (R.project o)
  hidden : ∀ o, T.ok o = true →
    R.index o ∉ (X.frame.disclosed (R.project o)).map Prod.fst
  domain : ∀ o, T.ok o = true → R.context o = I.domain (R.pkOf o)
  core : ∀ k o π, T.ok o = true → R.pkOf o = I.pk k →
    CompatPair (T.fs 0) R.slot (T.stmt 0 o) (T.proof 0 o) π →
      (Y).frame.CoreHolds k o (R.core o π)

omit [Field F] [Module F G] in
theorem old_wiring (o : Packet) (w : X.frame.Wired (R.project o)) : (Y).frame.Wired o := by
  intro p
  refine ⟨fun b hb => ?_,?_⟩
  · change b < (_ ++ [R.point o]).length
    rw [List.length_append]
    exact (w p).1 b hb |>.trans_le (Nat.le_add_right _ _)
  · rw [show ((Y).frame.meaning p).commits ((Y).frame.statement p o) = _
      from (w p).2]
    apply List.map_congr_left
    intro b hb
    change _ = (X.frame.commitments (R.project o) ++ [R.point o]).getD b 0
    simp only [List.getD, List.getElem?_append_left ((w p).1 b hb)]

theorem old_guard (o : Packet) (ok : T.ok o = true) (prior : R.Local X) (core : R.Core X)
    (M : Fin L → Msg) (h : (Y).frame.admits M) : (Y).frame.Linked M o := by
  intro p
  have E : (((Y).frame.wire p o).filterMap fun b =>
      (((Y).frame.indices o)[b]?).map fun i => (Y).frame.enc (M i)) =
      ((X.frame.wire p (R.project o)).filterMap fun b =>
        ((X.frame.indices (R.project o))[b]?).map fun i => X.frame.enc (M i)) := by
    apply List.filterMap_congr
    intro b hb
    have lt : b < (X.frame.indices (R.project o)).length := by
      rw [core.length o ok]
      exact (prior.wired o ok p).1 b hb
    simp only [rebuild, List.getElem?_append_left lt]
  rw [E]
  exact prior.issuance M h o ok p

theorem sound (prior : R.Local X) (core : R.Core X) (transport : R.Transport X) :
    (Y).Sound := by
  refine ⟨core.domain,fun o h => R.old_wiring X o (prior.wired o h),core.core,?_,
    fun M a o h => R.old_guard X o h prior core M a⟩
  exact fun p o π h hp => prior.plugins p o _ h (transport p o π h hp)

/- The extra wire can only select the new commitment. Reuse an old
commitment instead by applying Extension.install directly to X. -/
variable (A : Frame.Addition F G Packet Full) (D : Extension A H Chal L Msg)

local notation "E" => D.setting (S := T) A

structure Additional : Prop where
  wire : ∀ o, (E).ok o = true → A.wire o = [R.offset X (A.original o)]
  commits : ∀ o, (E).ok o = true →
    A.meaning.commits (A.statement o) = [R.point (A.original o)]
  holds : ∀ o π, (E).ok o = true →
    CompatPair D.fs D.slot (A.statement o) (D.proof o) π →
      A.meaning.Holds X.frame.pg (A.statement o) (D.read o π)
  guard : ∀ M, X.frame.admits M → R.restrict M → D.restrict M →
    ∀ o, (E).ok o = true →
      A.meaning.iss (A.statement o) [X.frame.enc (M (R.index (A.original o)))]

theorem disjoint (prior : R.Local X) (extra : R.Additional X A D)
    (o : Full) (ok : (E).ok o = true) (p : Fin P) :
    (A.wire o).Disjoint ((Y).frame.wire p (A.original o)) := by
  rw [extra.wire o ok,List.disjoint_left]
  intro b mem bad
  obtain rfl := List.mem_singleton.mp mem
  exact Nat.lt_irrefl _ ((prior.wired _ (Bool.and_eq_true_iff.mp ok).1 p).1 _ bad)

theorem ready (core : R.Core X) (extra : R.Additional X A D) : D.Ready (Y) A := by
  refine ⟨?_,extra.holds,?_⟩
  · intro o ok
    unfold Frame.Addition.Wiring
    rw [extra.wire o ok,extra.commits o ok]
    simp [rebuild,offset,List.getD]
  · rintro M ⟨adm,r⟩ d o ok
    unfold Frame.Addition.Guard
    rw [extra.wire o ok,← core.length _ (Bool.and_eq_true_iff.mp ok).1]
    simpa [rebuild] using extra.guard M adm r d o ok

/-- Inputs for the incremental probability theorem on the changed
request. The caller must bound the new verifier's multiplicity, nonce
binding and incompatibility and the enlarged client's query counts. -/
theorem revalidated (prior : R.Local X) (core : R.Core X) (transport : R.Transport X)
    (extra : R.Additional X A D) :
    (Y).Sound ∧ D.Ready (Y) A ∧ (D.install (Y) A).Sound :=
  ⟨R.sound X prior core transport,R.ready X A D core extra,
    D.sound (Y) A (R.sound X prior core transport) (R.ready X A D core extra)⟩

end Append
end Socket.Credential.Pair

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.R2Annex

/-!
# P5.10 The structure of an honest run

`HInv`: the rows are those of `g`, the generators (`rows0`) and the added elements (`Item`:
a hash-to-curve answer at a slot, or an issued signature, `itemRow`); the issued records
(`issuedFrom`), the count and the slots follow the added elements; the slots are distinct, at least
`n0` and below the next slot; every issued `e` has `x + e ≠ 0`. `envH_inv`, `handlerH_inv`: one
step keeps it; `algRunSt_inv`: it holds at the end of a run.
-/

namespace Agm.Bbs
open OracleComp OracleSpec Star

/-- An element added by the honest environment: a hash-to-curve answer at a slot, or an issued
signature. -/
inductive Item (F : Type) where
  | h2c (s : ℕ)
  | iss (msgs : List F) (e : F)

variable {F : Type} [Field F]

/-- The row of an added element. -/
def itemRow (ip : IssuerParams F) (x : F) (n0 nh : ℕ) : Item F → Option (Fin (n0 + nh)) → F
  | .h2c s => unitRow s
  | .iss msgs e => (x + e)⁻¹ • issuerB ip (fun k => (genRow k : Option (Fin (n0 + nh)) → F)) msgs

/-- The issued `(position, e)` of the added elements, the first at position `p`. -/
def issuedFrom : ℕ → List (Item F) → List (ℕ × F)
  | _, [] => []
  | p, .h2c _ :: rest => issuedFrom (p + 1) rest
  | p, .iss _ e :: rest => (p, e) :: issuedFrom (p + 1) rest

/-- The slots of the hash-to-curve answers. -/
def h2cSlots : List (Item F) → List ℕ
  | [] => []
  | .h2c s :: rest => s :: h2cSlots rest
  | .iss _ _ :: rest => h2cSlots rest

omit [Field F] in
theorem issuedFrom_append (p : ℕ) (items : List (Item F)) (it : Item F) :
    issuedFrom p (items ++ [it]) = issuedFrom p items ++ (match it with
      | .iss _ e => [(p + items.length, e)]
      | .h2c _ => []) := by
  induction items generalizing p with
  | nil => cases it <;> simp [issuedFrom]
  | cons a items ih =>
      cases a <;> simp only [List.cons_append, issuedFrom, ih, List.length_cons, List.cons_append] <;>
        cases it <;> simp [Nat.add_assoc, Nat.add_comm 1]

omit [Field F] in
theorem h2cSlots_append (items : List (Item F)) (it : Item F) :
    h2cSlots (items ++ [it]) = h2cSlots items ++ (match it with
      | .h2c s => [s]
      | .iss _ _ => []) := by
  induction items with
  | nil => cases it <;> simp [h2cSlots]
  | cons a items ih => cases a <;> simp [h2cSlots, ih]

/-- The rows of `g` and the generators. -/
def rows0 (n0 nh : ℕ) : List (Option (Fin (n0 + nh)) → F) := gRow :: (List.range n0).map unitRow

variable [DecidableEq F] {Lbl : Type}

/-- **The honest run's structure**: the rows are those of `g`, the generators and the added
elements; the issued records, the count and the slots follow the added elements. -/
def HInv (ip : IssuerParams F) (x : F) (n0 nh : ℕ)
    (σ : HState F Lbl × List (Option (Fin (n0 + nh)) → F)) : Prop :=
  ∃ items : List (Item F),
    σ.2 = rows0 n0 nh ++ items.map (itemRow ip x n0 nh) ∧ σ.1.count = items.length ∧
    σ.1.issued = issuedFrom (1 + n0) items ∧
    n0 ≤ σ.1.slot ∧ (∀ s ∈ h2cSlots items, n0 ≤ s ∧ s < σ.1.slot) ∧ (h2cSlots items).Nodup ∧
    ∀ msgs e, Item.iss msgs e ∈ items → x + e ≠ 0

variable {G : Type} [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq Lbl]
  [SampleableType F]

omit [DecidableEq G] in
/-- One step of the tracked honest environment keeps `HInv`. -/
theorem envH_inv (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
    (t : Fin (n0 + nh) → G) (r : EReq F Lbl)
    (σ : HState F Lbl × List (Option (Fin (n0 + nh)) → F)) (hσ : HInv ip x n0 nh σ)
    (y : (ERep r × List G) × (HState F Lbl × List (Option (Fin (n0 + nh)) → F)))
    (hy : y ∈ support (((envH ip x n0 nh genLbl g t).step r).run σ)) : HInv ip x n0 nh y.2 := by
  rw [envH_run] at hy
  obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  obtain ⟨items, hrows, hcount, hiss, hn0, hslots, hnd, hok⟩ := hσ
  cases r with
  | h2c l =>
      simp only [hStep] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨items, by simpa using hrows, hcount, hiss, hn0, hslots, hnd, hok⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨items ++ [.h2c σ.1.slot], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hrows, itemRow]
        · simp [hcount]
        · simp [issuedFrom_append, hiss]
        · simp only; omega
        · intro s hs
          rw [h2cSlots_append] at hs
          simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · have := hslots s hs; simp only; omega
          · simp only; omega
        · rw [h2cSlots_append, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          have := hslots a ha
          omega
        · intro msgs e he
          simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at he
          exact hok msgs e he
  | issue msgs =>
      simp only [hStep] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨items, by simpa using hrows, hcount, hiss, hn0, hslots, hnd, hok⟩
      · obtain ⟨e, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨items, by simpa using hrows, hcount, hiss, hn0, hslots, hnd, hok⟩
        · rename_i hx
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          refine ⟨items ++ [.iss msgs e], ?_, ?_, ?_, hn0, ?_, ?_, ?_⟩
          · simp [hrows, itemRow]
          · simp [hcount]
          · simp [issuedFrom_append, hiss, hcount]
          · intro s hs
            rw [h2cSlots_append] at hs
            simp only [List.append_nil] at hs
            exact hslots s hs
          · rw [h2cSlots_append, List.append_nil]
            exact hnd
          · intro msgs' e' he
            simp only [List.mem_append, List.mem_singleton, Item.iss.injEq] at he
            rcases he with he | ⟨-, rfl⟩
            · exact hok msgs' e' he
            · exact hx
  | coins n =>
      simp only [hStep] at hz
      obtain ⟨v, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨items, by simpa using hrows, hcount, hiss, hn0, hslots, hnd, hok⟩

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]

/-- One handler step keeps `HInv` of the environment state. -/
theorem handlerH_inv (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
    (t : Fin (n0 + nh) → G) (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (q : GroupModel.Interaction.Explained F (Req H (EReq F Lbl)) (Grp G))
    (st : GState F G H (envH ip x n0 nh genLbl g t).σ) (hst : HInv ip x n0 nh st.envState)
    (y) (hy : y ∈ support ((handler A (envH ip x n0 nh genLbl g t) q).run st)) :
    HInv ip x n0 nh y.2.envState := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash hh =>
      rw [handler_hash_run] at hy
      split at hy
      · simp only [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact hst
      · obtain ⟨c, _, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
        simp only [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact hst
  | env r =>
      rw [handler_env_run] at hy
      obtain ⟨p, hp, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact envH_inv ip x n0 nh genLbl g t r _ hst p hp

/-- **At the end of an honest run**, `HInv` holds. -/
theorem algRunSt_inv (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
    (t : Fin (n0 + nh) → G) (A : AlgStarSetting F G m Stmt Proof Commit H Out) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G)
    (z : AlgResult A × (envH ip x n0 nh genLbl g t).σ)
    (hz : z ∈ support (algRunSt A (envH ip x n0 nh genLbl g t) P inp gens)) :
    HInv ip x n0 nh z.2 := by
  simp only [algRunSt] at hz
  obtain ⟨σ₀, h0, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨⟨out, st⟩, h1, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨⟨ω, st'⟩, h2, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  simp only [support_pure, Set.mem_singleton_iff] at hz h0
  subst hz h0
  have hinit : HInv ip x n0 nh ((⟨fun _ => none, genPos genLbl n0, n0, 0, []⟩ : HState F Lbl),
      (((g, gRow) :: (List.range n0).map fun k => (tAt t k, unitRow k)).map Prod.snd)) :=
    ⟨[], by simp [rows0, Function.comp_def], rfl, rfl, le_refl _, by simp [h2cSlots],
      by simp [h2cSlots], by simp⟩
  have hst := OracleComp.simulateQ_run_preserves_inv_of_query (handler A (envH ip x n0 nh genLbl g t))
    (fun st => HInv ip x n0 nh st.envState)
    (fun q s hs y hy => handlerH_inv ip x n0 nh genLbl g t A q s hs y hy) _ _ hinit (out, st) h1
  obtain ⟨-, he⟩ := loop_keep A m _ st ω st' h2
  show HInv ip x n0 nh st'.envState
  rw [he]
  exact hst

end Agm.Bbs

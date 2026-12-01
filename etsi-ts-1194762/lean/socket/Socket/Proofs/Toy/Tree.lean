-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Toy.Socket
import Socket.Proofs.Tree1.S2
import Socket.Proofs.UnforgeT.Theorem

/-!
# P5.8 Non-vacuity: a toy socket with a one-round tree plugin

The M1 toy setting (`toyS`: two Schnorr proofs on statements `(key, nonce)`, the toy issuer
`toyI`), with the plugin at entry `1` now a **tree proof**: one round (`μ = 1`), arity `k = 3`,
the round's slot `toySlot1` (compatible when different, `ell = 1`, symmetric). Its compact form
`toyTF` is Schnorr's: no checks, the transcript `pre 0` the first message, the challenge its own.
Its extractor uses two leaves of the tree (`toyTreeExt`): Schnorr is 2-special sound, so it is
`(3)`-special sound (`toyTree_sound`).

`toyT_hyps`: `OneRound`, `Consistent` and `Bounded 1` for the layout (`1 ≤ μ`, symmetric
compatibility), and `CoreSound`, `PlugSound`, `Wired`, `DisclosedOKT`, `DomOKT`, `IssLinkT`,
`NonceBoundT` all hold; `toyT_xt`, `toyT_s2` and `toyT_unforge` are (XT₁), (S2_T₁) and (U_T₁) for
it.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Toy

open Star

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [DecidableEq G] {N : Type} [DecidableEq N]

/-- Schnorr as a one-round tree proof: no checks, the first message, the challenge. -/
def toyTF (g : G) : TreeFS 1 (G × N) (F × F) F (fun _ => G) where
  checks _ _ := true
  pre _ s π := π.2 • g - π.1 • s.1
  chal _ _ π := π.1

/-- The round's slot: arity `3`, `toySlot1`. -/
def toyTS : TreeSlot 1 F := ⟨fun _ => 3, fun _ => toySlot1⟩

/-- The extractor from a transcript tree: Schnorr's witness from leaves `0` and `1`. -/
def toyTreeExt (g : G) : (G × N) → (((r : Fin 1) → Fin (toyTS (F := F).arity r)) → F × F) →
    (schnorrMeaning (F := F) (Stmt := G × N) g Prod.fst).Result :=
  fun _ t => .inl ([], schnorrWit (F := F) id (t fun _ => ⟨0, by simp [toyTS]⟩)
    (t fun _ => ⟨1, by simp [toyTS]⟩))

/-- The tree plugin at entry `1`. -/
def toyTree (g : G) (N : Type) : LayoutProof 2 F (Fin 2 → (G × N) × (F × F)) :=
  .tree 1 (fun _ => 1) (toyTS (F := F)) (G × N) (F × F) (fun _ => G) (toyTF (N := N) g)
    (fun o => (o 1).1) (fun o => (o 1).2)

/-- The toy socket with a tree plugin. -/
def toyXT (g : G) (N : Type) : LayoutSocket F G 1 1 (toyS (F := F) g N) (toyI (F := F) g) where
  sg := ⟨g, g, fun _ => g⟩
  pg := ⟨g, g⟩
  core := 0
  coreSlot := toySlot1
  coreC _ := []
  cidx _ := []
  discl _ := []
  dom _ := 0
  pkOf s := s.1
  coreExt _ π₁ π₂ := .key (-schnorrWit id π₁ π₂)
  plug _ := toyTree g N
  meaning _ := schnorrMeaning (F := F) g Prod.fst
  ext _ := toyTreeExt (N := N) g
  wire _ _ := []

omit [Fintype F] [SampleableType F] [DecidableEq G] [DecidableEq N] in
/-- **The toy tree plugin is tree special sound.** -/
theorem toyTree_sound (g : G) (pg : PedGens G) :
    TreeSound (toyTF (N := N) g) (toyTS (F := F)) (schnorrMeaning g Prod.fst) pg
      (toyTreeExt g) := by
  intro s t ht
  refine ⟨List.Forall₂.nil, fun _ => ?_⟩
  obtain ⟨-, hpre, -, hcomp⟩ := ht
  have hfm := hpre (fun _ => ⟨0, by simp [toyTS]⟩) (fun _ => ⟨1, by simp [toyTS]⟩) 0
    (fun r' h => absurd h (Fin.not_lt_zero _))
  have hne := hcomp (fun _ => ⟨0, by simp [toyTS]⟩) (fun _ => ⟨1, by simp [toyTS]⟩) 0
    (fun r' h => absurd h (Fin.not_lt_zero _)) (by simp [Fin.ext_iff])
  simp only [toyTS, toySlot1, slot1, id, decide_eq_true_eq] at hne
  exact schnorrWit_spec g Prod.fst id s _ _ hfm hne

omit [DecidableEq G] [DecidableEq N] in
/-- **The hypotheses of (XT₁), (S2_T₁) and (U_T₁) hold for the toy socket.** -/
theorem toyT_hyps [Fintype N] {Msg : Type} (g : G) (hg : g ≠ 0) (enc : Msg → F)
    (issOK : (Fin 1 → Msg) → Prop) :
    (∀ t, ((toyXT (F := F) g N).layout.proof t).OneRound) ∧
    (∀ t, ((toyXT (F := F) g N).layout.proof t).Consistent (toyS (F := F) g N)) ∧
    (∀ t, ((toyXT (F := F) g N).layout.proof t).Bounded 1) ∧
    (toyXT (F := F) g N).CoreSound ∧ (toyXT (F := F) g N).PlugSound ∧
    (toyXT (F := F) g N).Wired ∧ DisclosedOKT (toyXT (F := F) g N) enc (fun _ => []) ∧
    DomOKT (toyXT (F := F) g N) ∧ IssLinkT (toyXT (F := F) g N) enc issOK ∧
    NonceBoundT (toyBinds (G := G) (N := N)) (fun _ => 1) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_, fun _ => toyTree_sound g _,
    fun _ _ _ => ⟨by simp [toyXT], by simp [toyXT]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => trivial, fun _ s => ?_⟩
  · refine Fin.cases ?_ (fun p => ?_) t
    · trivial
    · rfl
  · refine Fin.cases trivial (fun p => ?_) t
    intro r o
    refine ⟨rfl, rfl, fun o' h => ?_⟩
    have h' := (toyS (F := F) g N).hashIn_inj 1 _ _ _ _ h
    refine ⟨h'.1, fun r' _ => ⟨?_, fun hlt => absurd hlt (by
      rw [Subsingleton.elim r' r]; exact lt_irrefl r)⟩⟩
    have hr' : r' = 0 := Subsingleton.elim _ _
    subst hr'
    simpa [toyS, toyTF, schnorrFS] using h'.2
  · refine Fin.cases ⟨toySlot1_bound, le_rfl⟩ (fun p => ?_) t
    refine ⟨le_rfl, fun r => ⟨by simp [toyTS], toySlot1_bound, le_rfl, fun c c' => ?_⟩⟩
    simp only [toyTS, toySlot1, slot1, id, ne_comm]
  · intro k s π₁ π₂ hpk h
    have hw := schnorrWit_spec g Prod.fst id s π₁ π₂ h.1.2.2.1 h.1.2.2.2
    have hpk' : s.1 = (toyI (F := F) g).sk k • g := hpk
    show (toyI (F := F) g).sk k + -schnorrWit id π₁ π₂ = 0
    rw [hpk', ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hw
    have h0 := hw.resolve_right hg
    rw [sub_eq_zero] at h0
    rw [← sub_eq_add_neg, sub_eq_zero]
    exact h0.symm
  · classical
    refine le_trans (Finset.card_le_card fun n hn => ?_) (Finset.card_singleton s.2).le
    rw [Finset.mem_singleton]
    rw [Finset.mem_filter] at hn
    exact hn.2.symm

/-- **(XT₁) for the toy layout.** -/
theorem toyT_xt [Inhabited F] (g : G) :
    xtOneRoundStatement (toyS (F := F) g N) (toyXT (F := F) g N).layout 1 :=
  xtOneRound _ _ 1

/-- **(S2_T₁) for the toy socket.** -/
theorem toyT_s2 [Inhabited F] (g : G) : s2TreeOneRoundStatement (toyXT (F := F) g N) 1 :=
  s2TreeOneRound _ 1

/-- **(U_T₁) for the toy socket.** -/
theorem toyT_unforge [Inhabited F] [Fintype N] [SampleableType N] {Msg : Type}
    [DecidableEq Msg] [Inhabited Msg] (g : G) (enc : Msg → F) (issOK : (Fin 1 → Msg) → Prop) :
    unforgeTreeOneRoundStatement (toyXT (F := F) g N) enc issOK toyBinds (fun _ => 1)
      (fun _ => []) 1 :=
  unforgeTreeOneRound _ _ _ _ _ _ 1

end Socket.Toy

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Toy.Slots
import Socket.Proofs.Unforge.Theorem
import Socket.Proofs.S2

/-!
# P1.26 Non-vacuity: a toy socket meeting the hypotheses of (S2) and (U)

Two Schnorr proofs in slot 1 (`toySlot1`, `ell = 1`), statements `(key, nonce)`:
- proof 0, the toy core: knowledge of the issuer's secret `x` with `x·g = pk`; its extractor
  returns the key outcome `.key (−x)`, so `CoreSound` holds by construction (for `g ≠ 0`);
- proof 1, a Schnorr plugin (`schnorrMeaning`, no commitments).
The toy issuer has `L = 1`, key `x`, public key `x·g`, and refuses every vector.

`toy_hyps`: the slot bounds, `CoreSound`, `PlugSound`, `Wired`, `DisclosedOK`, `DomOK`,
`IssLink` and `NonceBound` (`ν = 1`: a statement binds only its own nonce) all hold;
`toy_s2` and `toy_unforge` are the theorems (S2) and (U) for it.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Toy

open Star

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G] [Module F G] [DecidableEq G] {N : Type} [DecidableEq N]

/-- The toy setting: two Schnorr proofs on statements `(key, nonce)`, tagged hash inputs. -/
def toyS (g : G) (N : Type) :
    StarSetting 2 (fun _ => G × N) (fun _ => F × F) (fun _ => G) (Fin 2 × (G × N) × G) F
      (Fin 2 → (G × N) × (F × F)) where
  fs _ := schnorrFS g Prod.fst id
  stmt i o := (o i).1
  proof i o := (o i).2
  hashIn i s c := (i, s, c)
  hashIn_inj _ _ _ _ _ h := by simp only [Prod.mk.injEq, true_and] at h; exact h
  ok _ := true

/-- The toy issuer: key `x`, public key `x·g`, domain `0`; it refuses every vector. -/
def toyI (g : G) : Issuer F G 1 where
  K := F
  keyGen := $ᵗ F
  PK := G
  pk x := x • g
  sk x := x
  dom _ := 0
  sign _ _ := none

/-- The toy socket. -/
def toyX (g : G) (N : Type) : PairSocket F G 1 1 (toyS (F := F) g N) (toyI (F := F) g) where
  sg := ⟨g, g, fun _ => g⟩
  pg := ⟨g, g⟩
  slot _ := toySlot1
  coreC _ := []
  cidx _ := []
  discl _ := []
  dom _ := 0
  pkOf s := s.1
  coreExt _ π₁ π₂ := .key (-schnorrWit id π₁ π₂)
  meaning _ := schnorrMeaning (F := F) g Prod.fst
  ext _ := schnorrExt (F := F) g Prod.fst id
  wire _ _ := []

/-- A statement binds its own nonce. -/
def toyBinds (_i : Fin 2) (s : G × N) (n : N) : Prop := s.2 = n

omit [DecidableEq G] [DecidableEq N] in
/-- **The hypotheses of (S2) and (U) hold for the toy socket.** -/
theorem toy_hyps [Fintype N] {Msg : Type} (g : G) (hg : g ≠ 0) (enc : Msg → F)
    (issOK : (Fin 1 → Msg) → Prop) :
    (∀ i, ((toyX (F := F) g N).slot i).Bound ∧ ((toyX (F := F) g N).slot i).ell ≤ 1) ∧
    (toyX (F := F) g N).CoreSound ∧ (toyX (F := F) g N).PlugSound ∧ (toyX (F := F) g N).Wired ∧
    DisclosedOK (toyX (F := F) g N) enc (fun _ => []) ∧ DomOK (toyX (F := F) g N) ∧
    IssLink (toyX (F := F) g N) enc issOK ∧
    NonceBound (toyBinds (G := G) (N := N)) (fun _ => 1) := by
  refine ⟨fun _ => ⟨toySlot1_bound, le_rfl⟩, ?_, fun _ => schnorr_pairSound g Prod.fst _,
    fun _ _ _ => ⟨by simp [toyX], by simp [toyX]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => trivial, fun _ s => ?_⟩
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

/-- **(S2) for the toy socket.** -/
theorem toy_s2 [Inhabited F] (g : G) : s2PairStatement (toyX (F := F) g N) 2 1 :=
  s2Pair _ 2 1

/-- **(U) for the toy socket.** -/
theorem toy_unforge [Inhabited F] [Fintype N] [SampleableType N] {Msg : Type}
    [DecidableEq Msg] [Inhabited Msg] (g : G) (enc : Msg → F) (issOK : (Fin 1 → Msg) → Prop) :
    unforgeStatement (toyX (F := F) g N) enc issOK toyBinds (fun _ => 1) (fun _ => []) 2 1 :=
  unforge _ _ _ _ _ _ 2 1

end Socket.Toy

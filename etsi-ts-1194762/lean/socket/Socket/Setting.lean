-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Contract
import Socket.Games

/-!
# S0.8 The core and the socket of a presentation (pair slots)

**The setting.** A presentation of one credential with `P` plugins is Theorem A's star setting
`S : StarSetting (P + 1) …` (reused unchanged): entry `0` is the core (the BBS proof with
committed disclosures), entry `p + 1` is plugin `p`. All proofs hash into one random oracle with
the answer type `Chal`; `S.hashIn_inj` is the per-proof injective encoding of the challenge input
(PLAN.md v2 §2, Binding: each plugin brings it, or `Tr`; WP5 checks it).

**The core** (`CoreResult`, `coreHolds`): the extraction of CD-10 (L3 in `lean/agm`) for the
issuer key `x`: openings of the commitments `C_b` to the messages `m` at the committed indexes,
`m` equal to the disclosed scalars at the disclosed indexes, and a solution `(A, e)` of the
signature equation; or the key (`x + e = 0`); or `B(m) = 0`, a relation among the generators.
`CoreSound` is the core's special soundness, matched to CD-10 with assumption a) in its
signature-equation form.

**The socket** (`PairSocket`): per entry its pair slot; the core's commitments, committed indexes,
disclosed scalars, domain and public key; each plugin's meaning and extractor; and `wire p o`, the
positions among the core's commitments of plugin `p`'s commitments (EV-3).

Hypotheses (Props, all on the core or the plugins):
- `PairSocket.SlotBounds`: every slot's bound;
- `PairSocket.CoreSound`: the core's special soundness (CD-10);
- `PairSocket.PlugSound`: every plugin's 2-special soundness with compatibility;
- `PairSocket.Wired`: on accepted outputs, plugin `p`'s commitments are the core's at `wire p o`
  (EV-3, a matching statement).

`JointConclusion k o π₂`: the joint extraction's meaning for an output `o` and second proofs
`π₂`: the core's result holds for the key `sk k`; and if it is a solution of the signature
equation on `m`, every plugin's result is a failure event, an explicit Pedersen relation
(`PedRel`, two openings of one commitment), or openings of the core's commitments at `wire p o`
to the messages of `m` with the plugin relation when the issuance predicate holds.

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- The core's extraction result: openings and `(m, A, e)`, or the key's `e`, or the vector `m`
with `B(m) = 0`. -/
inductive CoreResult (F G : Type) (L : ℕ) where
  | sig (ops : List (F × F)) (m : Fin L → F) (A : G) (e : F)
  | key (e : F)
  | genRel (m : Fin L → F)

/-- **The core's meaning** for the issuer scalar `x`, the generators, the statement's domain,
commitments, committed indexes and disclosed scalars. -/
def coreHolds {L : ℕ} {StmtC : Type} (sg : SigGens G L) (pg : PedGens G) (x : F)
    (dom : StmtC → F) (C : StmtC → List G) (cidx : StmtC → List (Fin L))
    (discl : StmtC → List (Fin L × F)) (s : StmtC) : CoreResult F G L → Prop
  | .sig ops m A e =>
      List.Forall₂ (Opens pg) (C s) ops ∧ ops.map Prod.fst = (cidx s).map m ∧
        (∀ jv ∈ discl s, m jv.1 = jv.2) ∧ SigEq sg (dom s) x m A e
  | .key e => x + e = 0
  | .genRel m => Bm sg (dom s) m = 0

/-- An explicit Pedersen relation: two different openings of one commitment. -/
def PedRel (pg : PedGens G) (a b : F × F) : Prop :=
  a ≠ b ∧ (a.1 - b.1) • pg.Y0 + (a.2 - b.2) • pg.Y1 = 0

/-- **The socket of a presentation** with `P` plugins in the pair slots (see the module
docstring). -/
structure PairSocket (F G : Type) [Field F] [AddCommGroup G] [Module F G] (L P : ℕ)
    {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
    (S : StarSetting (P + 1) Stmt Proof Commit H Chal Out) (I : Issuer F G L) where
  sg : SigGens G L
  pg : PedGens G
  slot : (i : Fin (P + 1)) → PairSlot Chal
  coreC : Stmt 0 → List G
  cidx : Stmt 0 → List (Fin L)
  discl : Stmt 0 → List (Fin L × F)
  dom : Stmt 0 → F
  pkOf : Stmt 0 → I.PK
  coreExt : Stmt 0 → Proof 0 → Proof 0 → CoreResult F G L
  meaning : (p : Fin P) → Meaning F G (Stmt p.succ)
  ext : (p : Fin P) → Stmt p.succ → Proof p.succ → Proof p.succ → (meaning p).Result
  wire : Fin P → Out → List ℕ

namespace PairSocket

variable {L P : ℕ} {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : PairSocket F G L P S I)

/-- Every slot's bound (plugin side). -/
def SlotBounds [Fintype Chal] : Prop := ∀ i, (X.slot i).Bound

/-- **The core's special soundness** (CD-10, assumption a) in its signature-equation form): for
every key `k` and every core statement under `pk k`, a compatible pair gives a result that holds
for `sk k`. -/
def CoreSound : Prop :=
  ∀ (k : I.K) (s : Stmt 0) (π₁ π₂ : Proof 0), X.pkOf s = I.pk k →
    CompatPair (S.fs 0) (X.slot 0) s π₁ π₂ →
      coreHolds X.sg X.pg (I.sk k) X.dom X.coreC X.cidx X.discl s (X.coreExt s π₁ π₂)

/-- **Every plugin's 2-special soundness with compatibility** (plugin hypotheses). -/
def PlugSound : Prop :=
  ∀ p : Fin P, PairSound (S.fs p.succ) (X.slot p.succ) (X.meaning p) X.pg (X.ext p)

/-- **The wiring** (EV-3): on an accepted output, plugin `p`'s commitments are the core's at the
positions `wire p o`, which are positions of the core's commitments. -/
def Wired : Prop :=
  ∀ o, S.ok o = true → ∀ p : Fin P,
    (∀ b ∈ X.wire p o, b < (X.coreC (S.stmt 0 o)).length) ∧
    (X.meaning p).commits (S.stmt p.succ o) =
      (X.wire p o).map fun b => (X.coreC (S.stmt 0 o)).getD b 0

/-- The core's extraction result for output `o` and second core proof `π`. -/
def coreRes (o : Out) (π : Proof 0) : CoreResult F G L := X.coreExt (S.stmt 0 o) (S.proof 0 o) π

/-- **The joint conclusion** for the key `k`, an output `o` and second proofs `π₂` (see the module
docstring). -/
def JointConclusion (k : I.K) (o : Out) (π₂ : (i : Fin (P + 1)) → Proof i) : Prop :=
  coreHolds X.sg X.pg (I.sk k) X.dom X.coreC X.cidx X.discl (S.stmt 0 o)
    (X.coreRes o (π₂ 0)) ∧
  ∀ m A e opsC, X.coreRes o (π₂ 0) = .sig opsC m A e → ∀ p : Fin P,
    match X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) with
    | .inr b => (X.meaning p).breaks (S.stmt p.succ o) b
    | .inl (ops, w) =>
        (∃ a c, (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧
          PedRel X.pg a c) ∨
        (ops.map Prod.fst = (X.wire p o).map (fun b => (opsC.getD b (0, 0)).1) ∧
          ((X.meaning p).iss (S.stmt p.succ o) (ops.map Prod.fst) →
            (X.meaning p).rel (S.stmt p.succ o) ops w))

end PairSocket

end Socket

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Layout
import Socket.Setting

/-!
# T0.2 The socket of a presentation with a mixed layout (draft, M3 statement round)

`LayoutSocket`: as `PairSocket` (`Socket/Setting.lean`), but each of the `P` plugins is a proof of
a layout (`plug p : LayoutProof`): a pair proof at an entry, or a tree proof whose rounds are
entries. The core is a pair proof at entry `core` with its pair slot `coreSlot`. The layout of
the presentation (`layout`, for (XT)) is the core followed by the plugins.

Per plugin `p`: its meaning (over its own statement type, `LayoutProof.StmtT`), its extractor in
its slot's form (`LayoutProof.Ext`), and the wiring `wire p o` (EV-3).

Hypotheses (Props, on the core or the plugins), as for the pair socket:
- `CoreSound`: the core's special soundness (CD-10), unchanged;
- `PlugSound`: every plugin's soundness in its slot's form (`PairSound`, or `TreeSound`);
- `Wired`: on accepted outputs, plugin `p`'s commitments are the core's at `wire p o`.

`JointConclusion k o π₂ w`: as `PairSocket.JointConclusion`, with the second core proof `π₂` and
the plugins' extraction witnesses `w p` (a second proof, or a transcript tree).

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- **The socket of a presentation with a mixed layout** (see the module docstring). -/
structure LayoutSocket (F G : Type) [Field F] [AddCommGroup G] [Module F G] (L P : ℕ) {M : ℕ}
    {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
    (S : StarSetting M Stmt Proof Commit H Chal Out) (I : Issuer F G L) where
  sg : SigGens G L
  pg : PedGens G
  core : Fin M
  coreSlot : PairSlot Chal
  coreC : Stmt core → List G
  cidx : Stmt core → List (Fin L)
  discl : Stmt core → List (Fin L × F)
  dom : Stmt core → F
  pkOf : Stmt core → I.PK
  coreExt : Stmt core → Proof core → Proof core → CoreResult F G L
  plug : Fin P → LayoutProof M Chal Out
  meaning : (p : Fin P) → Meaning F G ((plug p).StmtT S)
  ext : (p : Fin P) → (plug p).Ext S (meaning p)
  wire : Fin P → Out → List ℕ

namespace LayoutSocket

variable {L P M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : LayoutSocket F G L P S I)

/-- The presentation's layout: the core, then the plugins. -/
def layout : TreeLayout M Chal Out (P + 1) :=
  ⟨Fin.cons (LayoutProof.pair X.core X.coreSlot) X.plug⟩

/-- **The core's special soundness** (CD-10), as `PairSocket.CoreSound`. -/
def CoreSound : Prop :=
  ∀ (k : I.K) (s : Stmt X.core) (π₁ π₂ : Proof X.core), X.pkOf s = I.pk k →
    CompatPair (S.fs X.core) X.coreSlot s π₁ π₂ →
      coreHolds X.sg X.pg (I.sk k) X.dom X.coreC X.cidx X.discl s (X.coreExt s π₁ π₂)

/-- **Every plugin's soundness** in its slot's form (plugin hypotheses). -/
def PlugSound : Prop :=
  ∀ p : Fin P, (X.plug p).Sound S X.pg (X.meaning p) (X.ext p)

/-- **The wiring** (EV-3), as `PairSocket.Wired`. -/
def Wired : Prop :=
  ∀ o, S.ok o = true → ∀ p : Fin P,
    (∀ b ∈ X.wire p o, b < (X.coreC (S.stmt X.core o)).length) ∧
    (X.meaning p).commits ((X.plug p).stmtAt S o) =
      (X.wire p o).map fun b => (X.coreC (S.stmt X.core o)).getD b 0

/-- The core's extraction result for output `o` and second core proof `π`. -/
def coreRes (o : Out) (π : Proof X.core) : CoreResult F G L :=
  X.coreExt (S.stmt X.core o) (S.proof X.core o) π

/-- Plugin `p`'s extraction result for output `o` and its extraction witnesses. -/
def plugRes (p : Fin P) (o : Out) (w : (X.plug p).Wit S) : (X.meaning p).Result :=
  (X.plug p).extAt S (X.meaning p) (X.ext p) o w

/-- **The joint conclusion** for the key `k`, an output `o`, the second core proof `π₂` and the
plugins' extraction witnesses `w`: as `PairSocket.JointConclusion`. -/
def JointConclusion (k : I.K) (o : Out) (π₂ : Proof X.core)
    (w : (p : Fin P) → (X.plug p).Wit S) : Prop :=
  coreHolds X.sg X.pg (I.sk k) X.dom X.coreC X.cidx X.discl (S.stmt X.core o) (X.coreRes o π₂) ∧
  ∀ m A e opsC, X.coreRes o π₂ = .sig opsC m A e → ∀ p : Fin P,
    match X.plugRes p o (w p) with
    | .inr b => (X.meaning p).breaks ((X.plug p).stmtAt S o) b
    | .inl (ops, wt) =>
        (∃ a c, (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧
          PedRel X.pg a c) ∨
        (ops.map Prod.fst = (X.wire p o).map (fun b => (opsC.getD b (0, 0)).1) ∧
          ((X.meaning p).iss ((X.plug p).stmtAt S o) (ops.map Prod.fst) →
            (X.meaning p).rel ((X.plug p).stmtAt S o) ops wt))

end LayoutSocket

end Socket

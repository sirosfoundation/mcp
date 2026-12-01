-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Extraction
import Socket.Proofs.Tree.Joint

/-! # Joint extraction for mixed multi-round layouts -/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- The named extractor obtains witnesses with the joint meaning of the core and all plugins. -/
theorem s2Tree (X : LayoutSocket F G L P S I) (ℓ : ℕ) : s2TreeStatement X ℓ := by
  intro hc hb hcore hplug hwired q k Pv hPv
  refine (treeExtractor_success S X.layout hc hb q Pv hPv).trans
    (prEvent_mono _ _ _ fun r hr => ?_)
  obtain ⟨o, ws, he, hok, hgood⟩ := hr
  refine ⟨o, ws, he, hok, fun hpk => ?_⟩
  exact jointTree X hcore hplug hwired k o (ws 0) (fun p => ws p.succ) hok hpk (hgood 0)
    (fun p => hgood p.succ)

end Socket

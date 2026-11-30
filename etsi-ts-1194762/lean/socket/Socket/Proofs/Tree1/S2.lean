-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Theorem
import Socket.Proofs.Tree.Joint

/-!
# P4.10 (S2_T₁) The joint extraction for one-round trees

`s2TreeOneRound : s2TreeOneRoundStatement X ℓ`: (XT₁) for the presentation's layout gives the
extractor and the accepted outputs with right witnesses; (J_T) turns them into the joint
conclusion (the core's witness is its second proof `ws 0`, plugin `p`'s is `ws p.succ`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(S2_T₁) The joint extraction for one-round trees.** -/
theorem s2TreeOneRound (X : LayoutSocket F G L P S I) (ℓ : ℕ) : s2TreeOneRoundStatement X ℓ := by
  intro hone hcons hbnd hcore hplug hwired q
  obtain ⟨E, hE⟩ := xtOneRound S X.layout ℓ hone hcons hbnd q
  refine ⟨E, fun k Pv hPv => (hE Pv hPv).1.trans (prEvent_mono _ _ _ fun r hr => ?_)⟩
  obtain ⟨o, ws, hr1, hok, hgood⟩ := hr
  refine ⟨o, ws, hr1, hok, fun hpk => ?_⟩
  exact jointTree X hcore hplug hwired k o (ws 0) (fun p => ws p.succ) hok hpk (hgood 0)
    (fun p => hgood p.succ)

end Socket

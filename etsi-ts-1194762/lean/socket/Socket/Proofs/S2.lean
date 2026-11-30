-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Joint
import Socket.Proofs.Extraction

/-!
# P1.11 (S2) The joint extraction for the pair slots

`s2Pair : s2PairStatement X d ℓ`: (X′) (`socketExtraction`) gives compatible pairs for every proof
of an accepted output with probability at least `ε − d(q+P+1)·ℓ/N`; on each such output under
`pk k`, (J) (`jointMeaning`) gives the joint conclusion for `k`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(S2) The joint extraction for the pair slots.** -/
theorem s2Pair (X : PairSocket F G L P S I) (d ℓ : ℕ) : s2PairStatement X d ℓ := by
  intro hd hκ hcore hplug hwired k Pv q hq
  have h := socketExtraction S X.slot d ℓ hd hκ Pv q hq
  refine le_trans (by push_cast at h ⊢; exact h) (prEvent_mono _ _ _ fun r hr => ?_)
  obtain ⟨o, π₂, hr, hok, hpairs⟩ := hr
  exact ⟨o, π₂, hr, hok, fun hpk => jointMeaning X hcore hplug hwired k o π₂ hok hpk hpairs⟩

end Socket

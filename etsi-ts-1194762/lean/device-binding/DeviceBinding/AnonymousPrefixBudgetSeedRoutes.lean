-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetSeedReads
import DeviceBinding.AnonymousFiniteReplayPlan

/-! # The real auxiliary route queries use the logged base seed reads -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon AuxiliaryXmd

variable {honest limbs : Nat}

/-- The signer challenge's physical implementation of the logical seed read
addresses the base namespace, irrespective of which replay trial comes next. -/
def baseSeedRead (payload dst : ByteArray) : OracleComp (Requests honest) BindingDigest :=
  (Requests honest).query (.inr (replayAddress 0 (b0Key payload dst)))

private def baseSeedPort (shake : ByteArray → Prefix128) :
    QueryImpl MixedPublicReads (OracleComp (Requests honest)) := fun
  | .inl (.inr k) => (Requests honest).query (.inr (replayAddress 0 k))
  | .inl (.inl n) => (Requests honest).query (.inl (.inl n))
  | .inr k => pure (shake k)

theorem baseSeedRead_resolve (shake : ByteArray → Prefix128) (payload dst : ByteArray) :
    simulateQ (baseSeedPort (honest := honest) shake) (auxiliarySeedRead payload dst) =
      baseSeedRead payload dst := by
  simp only [auxiliarySeedRead, simulateQ_spec_query, baseSeedPort, baseSeedRead]

/-- Each field attempt performs exactly the registered field B0 read,
then routes its B1 cell in the trial namespace. -/
theorem jobRoute_field_seed (reps trial : Nat) (root : BindingDigest) (payload : ByteArray) (r : Option SMRound) :
    jobRoute (honest := honest) (limbs := limbs) reps root payload (.field r trial) = (do
      let seed ← baseSeedRead (roleInput r root) (roleDST r)
      pure (scalarPoolRoute 1 trial (blockKey seed.val 1 (roleDST r)))) := rfl

/-- Each BBS attempt performs exactly the registered BBS B0 read,
then routes its B1 cell in the trial namespace. -/
theorem jobRoute_bbs_seed (reps trial : Nat) (root : BindingDigest) (payload : ByteArray) :
    jobRoute (honest := honest) (limbs := limbs) reps root payload (.bbs trial) = (do
      let seed ← baseSeedRead payload bbsTag
      pure (scalarPoolRoute 2 trial (blockKey seed.val 1 bbsTag))) := rfl

/-- Link and PA route selection use precisely the fields in the logged pin. -/
theorem jobRoute_role_address (r : Option SMRound) (root : BindingDigest) :
    (b0Key (roleInput r root) (roleDST r)) =
      b0Key (prefixFieldPayload (r.elim 1 fun _ => 2) (r.getD 0) root)
        (deviceFieldDST (r.elim 1 fun _ => 2)) := by
  cases r <;> rfl

/-- The retained center's actual extra SHA lookup is the same BBS seed
used by the prefix allowance. It preserves the per-key signing history. -/
theorem readCenter_seed (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (root : BindingDigest) (payload : ByteArray) :
    runWallet keys (readCenter root payload) logs =
      (fun seed => (⟨root,seed⟩,logs)) <$> auxiliarySeedRead payload bbsTag := by
  simp [runWallet, readCenter, walletStep, auxiliarySeedRead, simulateQ_bind, StateT.run_bind,
    StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp]

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

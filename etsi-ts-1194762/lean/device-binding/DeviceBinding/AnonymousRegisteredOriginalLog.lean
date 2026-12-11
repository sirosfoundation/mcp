-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredExperiment
import DeviceBinding.AnonymousDigestShakePass

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding

variable {honest : Nat} {A : Type}

/-- The per-key original signing history computed by the frozen wallet is the
same as the chronological successful calls retained in its replay row. -/
theorem byDevice_fixedWallet (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply) (P : OracleComp (WalletClient honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ (walletFixed sha shake tab) ((simulateQ walletRecord P).run (byDevice st.2))).run st =
      (fun z => ((z.1,byDevice z.2.2),z.2)) <$> (simulateQ (walletFixed sha shake tab) P).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure x => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,map_bind]
    rcases q with (n | ⟨i,m⟩) | q
    · simp [walletRecord,StateT.run_lift,simulateQ_map,StateT.run_map,walletFixed,signed]
      exact bind_congr fun r => ih r st
    · have step : (walletRecord (.inl (.inr (i,m)))).run (byDevice st.2) =
          (fun r => (r,(byDevice st.2).record i m r)) <$>
            ((WalletClient honest).query (.inl (.inr (i,m))) : OracleComp (WalletClient honest) _) := rfl
      rw [step]
      simp only [simulateQ_map,simulateQ_spec_query,walletFixed,signed,StateT.run,pure_bind,
        ← byDevice_advance]
      exact ih _ _
    · exact ih _ st

/-- The earliest row remains available even when it rejects or the selector
finds no sibling. Counting an unexplained acceptance cannot drop these runs. -/
theorem evalCollect_oldest {Q E : Type} (F : Q → E) (pick : Nat → List E → Q)
    (steps start : Nat) (later : List E) (original : E) :
    (evalCollect F pick steps start (later ++ [original])).getLast? = some original := by
  induction steps generalizing start later with
  | zero => simp [evalCollect]
  | succ n ih => exact ih (start+1) (_ :: later)

theorem registeredSchedule_oldest {E : Type} {limbs S T U V : Nat}
    (p : Profile) (F : PhaseIndex limbs S T U V → E) (center : E → Option Center) :
    (evalCollect F (selectOriginal center p S T U V) (passCount p limbs S T U V) 0 []).getLast? =
      some (F (.inl ())) := by
  unfold passCount
  rw [Nat.one_add]
  exact evalCollect_oldest F _ _ 1 [] _

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

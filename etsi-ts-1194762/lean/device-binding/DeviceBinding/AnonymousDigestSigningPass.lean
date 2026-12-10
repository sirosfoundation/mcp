-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestSigning

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat} {A B : Type}

abbrev WalletLog (h : Nat) := Signing.Log P256Scalar (SignRequest h)
abbrev PassState (h : Nat) := (fixedTape.World × fixedTape.Cursor) × Signing.PassLog P256Scalar (SignRequest h)

def ownCoin : QueryImpl unifSpec (OracleComp (Requests honest)) :=
  fun n => (Requests honest).query (.inl (.inl n))

/-- The tape is used only for the public program's wallet coin port. Its
cursor and signing ordinal restart each pass. The physical signer's coins
are drawn beneath this interpreter and never enter the wallet's tape. -/
noncomputable def passStep (route : ByteArray → ByteArray) :
    QueryImpl (Ports honest) (StateT (PassState honest) (OracleComp (Requests honest)))
  | .inl (.inl n) => fun st =>
    (fun z => (z.1,z.2,st.2)) <$> simulateQ ownCoin ((fixedTape.answer n).run st.1)
  | .inl (.inr (who,msg)) => fun st =>
    (fun r => (r,st.1,Signing.advanceLog st.2 (who,msg) r)) <$>
      ((Requests honest).query (.inl (.inr ⟨st.2.1,who,msg,route msg⟩)) : OracleComp (Requests honest) _)
  | .inr msg => StateT.lift ((Requests honest).query (.inr (route msg)))

noncomputable def pass (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A)
    (world : fixedTape.World) : OracleComp (Requests honest) ((A × WalletLog honest) × fixedTape.World) :=
  (fun z => ((z.1,z.2.2.2),z.2.1.1)) <$> (simulateQ (passStep route) P).run ((world,fixedTape.begin),0,[])

/-- Choose each route and wallet from the earlier pass results. The list
returned by this computation is newest first. The same wallet tape and
digest-aware signing cache persist through all of its routed passes. -/
noncomputable def collect (choose : Nat → List (A × WalletLog honest) →
    (ByteArray → ByteArray) × OracleComp (Ports honest) A) :
    Nat → Nat → List (A × WalletLog honest) → fixedTape.World →
      OracleComp (Requests honest) (List (A × WalletLog honest) × fixedTape.World)
  | 0, _, prev, world => pure (prev,world)
  | t+1, j, prev, world => do
    let (route,P) := choose j prev
    let (out,world') ← pass route P world
    collect choose t (j+1) (out :: prev) world'

/-- The original pass and every adaptive rerun share one prefilled response
function. Joint outputs retain the whole sequence of public outputs, logical
signing logs, final wallet tape, complete client cache and all true signer logs.
The address set is chosen once for every external finite SHA choice. -/
theorem collection_fixedFamily {W : Type} [Finite W] (sha : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (choose : W → Nat → List (A × WalletLog honest) →
      (ByteArray → ByteArray) × OracleComp (Ports honest) A)
    (T : Nat) (c : Cache honest) (logs : W → Logs honest) (world : fixedTape.World) :
    let program := fun w => collect (choose w) T 0 [] world
    ∃ addresses : List (Key honest), ∀ w,
      (Signing.Table.prefill (draw keys) addresses c >>= fun table =>
        simulateQ (Signing.Table.fixed (fun k => (table k).getD none)) (analytical (sha w) (program w) c (logs w))) =ᵈ
      simulateQ (Signing.Table.fixed (sha w)) (run keys (compiled (program w) c) (logs w)) :=
  compiled_fixedFamily sha keys _ c logs

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

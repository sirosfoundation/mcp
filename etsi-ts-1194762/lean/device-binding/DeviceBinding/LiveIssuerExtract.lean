-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ReplayAuxiliary
import DeviceBinding.LiveIssuerForge
import DeviceBinding.SigningPhysical

/-! # Transparent issuer port in the full first-accepting extraction schedule

Every replay makes its own physical credential requests through the same
external port. The schedule preserves the positional and private tapes and
counts every complete pass. Resolving the auxiliary port to any deterministic
response function recovers the original uncapped extractor exactly.
-/

namespace DeviceBinding.Signing.ReplayAuxiliary
open OracleComp OracleSpec Rewinding Star Socket

variable {E K V Q A B : Type} {Aux : OracleSpec E}

private def countedPass (op : Q → OracleComp (Table.Spec K V + Aux) A) :
    QueryImpl (unifSpec + rerunSpec Q A) (StateT (fixedTape.World × Nat) (OracleComp (Table.Spec K V + Aux)))
  | .inl n => StateT.lift ((Table.Spec K V + Aux).query (.inl (.inl n)))
  | .inr q => fun (world, n) =>
    (fun z => (z.1, z.2.1, n + 1)) <$>
      (simulateQ (relay Signing.fixedTapePassImpl) (op q)).run (world, fixedTape.begin)

private theorem countedPass_resolve (answers : (t : E) → Aux.Range t) (op : Q → OracleComp (Table.Spec K V + Aux) A)
    (t : Nat ⊕ Q) (st : fixedTape.World × Nat) :
    simulateQ (resolve answers) ((countedPass op t).run st) =
      (Signing.countedFixedTapePass (fun q => simulateQ (resolve answers) (op q)) t).run st := by
  rcases t with n | q
  · simp [countedPass, Signing.countedFixedTapePass, StateT.run_lift, resolve]
  · rcases st with ⟨w,n⟩
    simp [countedPass, Signing.countedFixedTapePass, Signing.fixedTapePass, StateT.run]
    exact congrArg (fun run => (fun z => (z.1, z.2.1, n + 1)) <$> run)
      (relay_fixed Signing.fixedTapePassImpl answers (op q) (w, fixedTape.begin))

def fullSchedule (op : Q → OracleComp (Table.Spec K V + Aux) A) (alg : OracleComp (unifSpec + rerunSpec Q A) B) :
    OracleComp (Table.Spec K V + Aux) (B × Nat) :=
  (fun z => (z.1,z.2.2)) <$> (simulateQ (countedPass op) alg).run (fixedTape.empty,0)

private theorem scheduleRun_resolve (answers : (t : E) → Aux.Range t) (op : Q → OracleComp (Table.Spec K V + Aux) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) (st : fixedTape.World × Nat) :
    simulateQ (resolve answers) ((simulateQ (countedPass op) alg).run st) =
      (simulateQ (Signing.countedFixedTapePass (fun q => simulateQ (resolve answers) (op q))) alg).run st := by
  induction alg using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, countedPass_resolve]
    exact bind_congr (fun z => ih z.1 z.2)

theorem fullSchedule_resolve (answers : (t : E) → Aux.Range t) (op : Q → OracleComp (Table.Spec K V + Aux) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) :
    simulateQ (resolve answers) (fullSchedule op alg) =
      Signing.fixedTapeSchedule (fun q => simulateQ (resolve answers) (op q)) alg := by
  simp only [fullSchedule, Signing.fixedTapeSchedule, simulateQ_map, scheduleRun_resolve]

variable {m q : Nat} {Stmt Proof Commit : Fin m → Type} {H Chal Out F Msg : Type}
variable [DecidableEq H] [Inhabited Chal] [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

noncomputable def fullExtract (S : StarSetting m Stmt Proof Commit H Chal Out) (slots : (i : Fin m) → PairSlot Chal)
    (P : OracleComp (WithSigner H Chal F Msg + Aux) Out) (q : Nat) :=
  fullSchedule (signedPosRun S P q) (FirstAccepting.alg (loggedSetting S) slots q)

theorem fullExtract_resolve (S : StarSetting m Stmt Proof Commit H Chal Out) (slots : (i : Fin m) → PairSlot Chal)
    (P : OracleComp (WithSigner H Chal F Msg + Aux) Out) (q : Nat) (answers : (t : E) → Aux.Range t) :
    simulateQ (resolve answers) (fullExtract S slots P q) =
      Signing.signingExtract S slots (simulateQ (resolve answers) P) q := by
  simp only [fullExtract, Signing.signingExtract, fullSchedule_resolve, signedPosRun_fixed]

variable [DecidableEq Msg]
variable {Point : Type} [Field F] [Fintype F] [AddCommGroup Point] [Module F Point]

noncomputable def withDevice (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)
    (P : OracleComp (Table.ReplySpec F Msg + Aux) Out) : OracleComp (unifSpec + Aux) Out :=
  (fun z => z.1.1) <$> (simulateQ (relay (signingImpl xModOrder G hash d))
    ((simulateQ (relay Table.forward) P).run (fun _ => none))).run []

theorem withDevice_resolve (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)
    (P : OracleComp (Table.ReplySpec F Msg + Aux) Out) (answers : (t : E) → Aux.Range t) :
    simulateQ (resolve answers) (withDevice xModOrder G hash d P) =
      deviceRun xModOrder G hash d (simulateQ (resolve answers) P) := by
  rw [withDevice, simulateQ_map, relay_fixed, relay_fixed]
  rfl

end DeviceBinding.Signing.ReplayAuxiliary

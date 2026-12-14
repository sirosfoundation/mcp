-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollision
import DeviceBinding.SignatureSaltPrivacy

namespace DeviceBinding.AnonymousEnrollment.HonestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open scoped Classical
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

/-- Only the enrolled public point and a signature are used by the wallet. -/
def filter (Q : PublicKey) (h : P256Scalar) :
    Option (Signing.Signature P256Scalar) → Option (P256Point × P256Scalar)
  | none => none
  | some sig =>
    let K := Signing.verificationPoint p256Generator Q.val h sig
    if h = 0 ∨ (p256Coordinates (deviceH p256_order_annihilates h K)).1 =
        (p256Coordinates Q.val).1 then none else some (K,sig.2 / sig.1)

variable {n : Nat} (keys : Fin n → EnrollmentSecret) (H : ByteArray → BindingDigest)
  (sh : ByteArray → Prefix128) (who : Fin n)
def atMessage (Q : PublicKey) (msg : ByteArray) : OracleComp (WalletClient n) (Option (P256Point × P256Scalar)) := do
  let d ← (WalletClient n).query (.inr (.inl (.inl msg)))
  let sig ← (WalletClient n).query (.inl (.inr (who,msg)))
  pure (filter Q (deviceSignatureRepresentative d) sig)

def run {A : Type} (P : OracleComp (WalletClient n) A) (log : Logs n) :=
  fixedPublic H sh (runWallet keys P log)

theorem one (log : Logs n) (msg : ByteArray) :
    Prod.fst <$> run keys H sh (atMessage who (honestPublicKey (keys who)) msg) log =
      deviceSignatureAttemptWithScale (keys who).val (deviceSignatureRepresentative (H msg)) := by
  simp only [run,atMessage,runWallet,simulateQ_bind,simulateQ_pure,simulateQ_spec_query,
    StateT.run_bind,StateT.run_pure,fixedPublic_bind,fixedPublic_sign]
  have digest :
      fixedPublic H sh ((walletStep keys (.inr (.inl (.inl msg)))).run log) = pure (H msg,log) := by
    simp only [walletStep,StateT.run_lift,fixedPublic,fixedMixedShake]
    rfl
  rw [digest,pure_bind]
  simp only [Signing.signingImpl,StateT.run,bind_assoc,pure_bind,map_bind,map_pure]
  unfold deviceSignatureAttemptWithScale
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro reply
  cases reply with
  | none => rfl
  | some sig =>
    let h := deviceSignatureRepresentative (H msg)
    let d := (keys who).val
    let pt := Signing.verificationPoint p256Generator (honestPublicKey (keys who)).val h sig
    have same : filter (honestPublicKey (keys who)) h (some sig) =
        (if h = 0 ∨ signatureChordExceptional d h pt then none else some (pt,sig.2 / sig.1)) := by
      unfold filter signatureChordExceptional
      dsimp only [pt,d,honestPublicKey]
      congr
    rw [show deviceSignatureRepresentative (H msg) = h from rfl, same]
    rfl
variable (msg : DeviceSignatureSalt → ByteArray)

def attempt (Q : PublicKey) : OracleComp (WalletClient n) (Option DeviceSignatureWithScale) := do
  let salt ← liftComp ($ᵗ DeviceSignatureSalt) (WalletClient n)
  Option.map (salt, ·) <$> atMessage who Q (msg salt)

private theorem run_bind {A B : Type} (P : OracleComp (WalletClient n) A)
    (k : A → OracleComp (WalletClient n) B) (log : Logs n) :
    run keys H sh (P >>= k) log = (run keys H sh P log >>= fun z => run keys H sh (k z.1) z.2) := by
  simp only [run,runWallet,simulateQ_bind,StateT.run_bind,fixedPublic_bind]

private theorem run_coins {A : Type} (p : ProbComp A) (log : Logs n) :
    run keys H sh (liftComp p (WalletClient n)) log = (fun x => (x,log)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind,run_bind,liftComp_query,map_bind]
    change ((fun x => (x,log)) <$> (unifSpec.query q : ProbComp (unifSpec.Range q)) >>= _) = _
    rw [bind_map_left]
    exact bind_congr ih

private theorem run_map {A B : Type} (P : OracleComp (WalletClient n) A)
    (f : A → B) (log : Logs n) :
    run keys H sh (f <$> P) log = (fun z => (f z.1,z.2)) <$> run keys H sh P log := by
  simp only [run,runWallet,simulateQ_map,StateT.run_map,fixedPublic,fixedMixedShake]

theorem attempt_eq (log : Logs n) :
    Prod.fst <$> run keys H sh (attempt who msg (honestPublicKey (keys who))) log =
      saltedSignatureWithScale (keys who).val msg H := by
  rw [attempt,run_bind,run_coins,bind_map_left,map_bind,saltedSignatureWithScale]
  apply bind_congr
  intro salt
  rw [run_map,← one keys H sh who log (msg salt)]
  simp only [Functor.map_map]

def capped (Q : PublicKey) : Nat → OracleComp (WalletClient n) (Option DeviceSignatureWithScale)
  | 0 => pure none
  | k+1 => do
    match ← attempt who msg Q with
    | none => capped Q k
    | some z => pure (some z)

/-- The live salted retry procedure reads only the selected public
key. The law holds for each initial history. Rejected attempts can
still have updated the signing log before the wallet retries. -/
theorem capped_eq (k : Nat) (log : Logs n) :
    Prod.fst <$> run keys H sh (capped who msg (honestPublicKey (keys who)) k) log =
      cappedDeviceSignatureWithScale (keys who).val msg H k := by
  induction k generalizing log with
  | zero => rfl
  | succ k ih =>
    rw [capped,run_bind,map_bind,cappedDeviceSignatureWithScale,cappedDeviceSignature,
      ← attempt_eq keys H sh who msg log,bind_map_left]
    apply bind_congr
    rintro ⟨_ | sig,logs⟩
    · simp only [cappedDeviceSignatureWithScale] at ih
      rw [attempt_eq]
      exact ih logs
    · obtain ⟨salt,K,zeta⟩ := sig
      rfl

end
end DeviceBinding.AnonymousEnrollment.HonestSigning

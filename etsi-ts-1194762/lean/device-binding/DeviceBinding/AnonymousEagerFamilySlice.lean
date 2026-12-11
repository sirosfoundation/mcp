-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredReplayRows
import DeviceBinding.AuxiliaryEagerRestrict

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding

/-- Restrict the eager table for all world/job pairs to one world. The joint
table uses the same fixed-tape law as the one-world table. -/
theorem eagerTable_slice {W Q A : Type} [Finite W] [Finite Q]
    (runs : W × Q → ProbComp A) (w : W) :
    (fun family q => family (w, q)) <$> fixedTape.eagerTable runs =ᵈ
      fixedTape.eagerTable (fun q => runs (w, q)) := by
  let _ := Fintype.ofFinite Q
  exact EagerRestrict.eagerTable_comp runs (fun q => (w, q))

variable {honest limbs coreCount L : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

/-- The signing prefill, SHAKE prefill, and eager wallet table can all be
sampled before picking the exterior SHA world. For every fixed world, its
slice gives the original adaptive row sequence in distribution. -/
theorem registeredRows_eagerFamily_common {W : Type} [Finite W] (H : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (initial : LocalShakeCache) (logs : W → Logs honest) :
    let P := registeredRow base I v parsed req source p pk nonce wallet
    let pick := selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V
    ∃ (signedAddrs : List (Key honest)) (shakeAddrs : Cache honest → List ByteArray),
      let family := do
        let s ← Signing.Table.prefill (draw keys) signedAddrs (fun _ => none)
        let t ← Signing.Table.prefill (fun _ => $ᵗ Prefix128) (shakeAddrs s) initial
        fixedTape.eagerTable (fun wq : W × PhaseIndex limbs S T U V =>
          let j := phase words wq.2
          signedPass ((H wq.1) ∘ j.fixed (H wq.1) base.transfer.reps) (fun k => (s k).getD none)
            (simulateQ (nativeAt (fun k => (t k).getD 0)) (j.wallet P)))
      ∀ w,
        ((fun F => evalCollect (fun q => F (w, q)) pick (passCount p limbs S T U V) 0 []) <$> family) =ᵈ
          ((fun z => z.1.1.1) <$> fixedRun (H w) keys (compiled
            (registeredRows base I v parsed req source p pk nonce wallet S T U V words initial)
            (fun _ => none)) (logs w)) := by
  intro P pick
  obtain ⟨addresses, shakes, law⟩ :=
    registeredRows_eagerFamily base I v parsed req source H keys p pk nonce wallet S T U V words initial logs
  refine ⟨addresses, shakes, fun w => ?_⟩
  simp only [map_bind]
  refine EvalDistEq.trans ?_ (law w)
  apply _root_.EvalDistEq.bind_right
  intro s
  apply _root_.EvalDistEq.bind_right
  intro t
  rw [bind_pure_comp]
  let runs := fun wq : W × PhaseIndex limbs S T U V =>
    let j := phase words wq.2
    signedPass ((H wq.1) ∘ j.fixed (H wq.1) base.transfer.reps) (fun k => (s k).getD none)
      (simulateQ (nativeAt (fun k => (t k).getD 0)) (j.wallet P))
  simpa only [Functor.map_map, Function.comp_apply, runs] using
    (eagerTable_slice runs w).map (fun F => evalCollect F pick (passCount p limbs S T U V) 0 [])

/-- Draw all row sequences with the common wallet table, then independently
draw the exterior SHA world and run any continuation on its selected rows. -/
theorem registeredRows_eagerFamily_beforeWorld {W : Type} [Finite W] (H : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (initial : LocalShakeCache) (logs : W → Logs honest) :
    let physical := fun w => (fun z => z.1.1.1) <$> fixedRun (H w) keys (compiled
      (registeredRows base I v parsed req source p pk nonce wallet S T U V words initial)
      (fun _ => none)) (logs w)
    ∃ family : ProbComp (W → List (LayoutRow base × WalletLog honest)),
      (∀ w, (fun F => F w) <$> family =ᵈ physical w) ∧
      ∀ (world : ProbComp W) {A : Type} (next : W → List (LayoutRow base × WalletLog honest) → ProbComp A),
        (family >>= fun F => world >>= fun w => next w (F w)) =ᵈ
          (world >>= fun w => physical w >>= next w) := by
  intro physical
  obtain ⟨addresses, shakes, law⟩ := registeredRows_eagerFamily_common base I v parsed req source
    H keys p pk nonce wallet S T U V words initial logs
  let P := registeredRow base I v parsed req source p pk nonce wallet
  let pick := selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V
  let family := do
    let s ← Signing.Table.prefill (draw keys) addresses (fun _ => none)
    let t ← Signing.Table.prefill (fun _ => $ᵗ Prefix128) (shakes s) initial
    fixedTape.eagerTable (fun wq : W × PhaseIndex limbs S T U V =>
      let j := phase words wq.2
      signedPass ((H wq.1) ∘ j.fixed (H wq.1) base.transfer.reps) (fun k => (s k).getD none)
        (simulateQ (nativeAt (fun k => (t k).getD 0)) (j.wallet P)))
  let rows := (fun F w => evalCollect (fun q => F (w, q)) pick (passCount p limbs S T U V) 0 []) <$> family
  have slice (w : W) : (fun F => F w) <$> rows =ᵈ physical w := by
    simpa only [rows, Functor.map_map, Function.comp_apply] using law w
  refine ⟨rows, slice, fun world A next => ?_⟩
  refine (OracleComp.EvalDistEq.bind_bind_swap rows world _).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro w
  rw [← bind_map_left]
  exact (slice w).bind_left (next w)

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestShake

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat} {A : Type}

/-- Presample one joint SHAKE completion for all runs of a finite family
of entire adaptive schedules, at a fixed digest-sensitive reply environment.
Every pass in a single schedule observes the same completion. -/
theorem shake_footprint {W : Type} [Finite W] (P : W → OracleComp ShakeProjection.RawShake A)
    (initial : LocalShakeCache) :
    ∃ addresses : List ByteArray, ∀ w,
      (Signing.Table.prefill (fun _ => $ᵗ Prefix128) addresses initial >>= fun tab =>
        simulateQ (Signing.Table.fixed (fun k => (tab k).getD 0)) (P w)) =ᵈ
      Signing.Table.run (fun _ => $ᵗ Prefix128) (P w) initial := by
  classical
  let _ := Fintype.ofFinite W
  choose per covers using fun w => Signing.Table.finiteKeys (P w)
  let addresses := (Finset.univ : Finset W).toList.flatMap per
  refine ⟨addresses,fun w => ?_⟩
  apply Signing.Table.fixedTableFrom
  apply IsQueryBoundP.of_imp _ (covers w)
  rintro (n | k) h
  · exact h
  · simp only [Signing.Table.outside, decide_eq_true_eq] at h ⊢
    intro mem
    exact h (List.mem_flatMap.mpr ⟨w, by simp, mem⟩)

/-- The list of digest-frame addresses and SHAKE footprint are chosen
before the external finite SHA world. SHAKE cells have independent public
draws outside the private coin tape. This law preserves all pass outputs
and logical signing logs jointly, together with the final private wallet tape. -/
theorem walletCollect_fixedTables {W : Type} [Finite W] (sha : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (choose : W → Nat → List (A × WalletLog honest) →
      (ByteArray → ByteArray) × OracleComp (WalletClient honest) A)
    (T : Nat) (logs : W → Logs honest) (world : fixedTape.World) (initial : LocalShakeCache) :
    ∃ (signedAddrs : List (Key honest)) (shakeAddrs : Cache honest → List ByteArray), ∀ w,
      (do let s ← Signing.Table.prefill (draw keys) signedAddrs (fun _ => none)
          let t ← Signing.Table.prefill (fun _ => $ᵗ Prefix128) (shakeAddrs s) initial
          simulateQ (Signing.Table.fixed (fun k => (t k).getD 0))
            (openCollect (sha w) (fun k => (s k).getD none) (choose w) T 0 [] world)) =ᵈ
      ((fun z => (z.1.1.1,z.1.1.2.1)) <$> fixedRun (sha w) keys
        (compiled (walletCollect (choose w) T 0 [] world initial) (fun _ => none)) (logs w)) := by
  classical
  let P := fun w => walletCollect (choose w) T 0 [] world initial
  obtain ⟨addresses,law⟩ := compiled_resolvedFamily sha keys P logs
  let raw := fun (s : Cache honest) w => openCollect (sha w) (fun k => (s k).getD none) (choose w) T 0 [] world
  choose shakes shakeLaw using fun s => shake_footprint (raw s) initial
  refine ⟨addresses,shakes,fun w => ?_⟩
  have sided := (law w).map (fun z => (z.1,z.2.1))
  simp only [map_bind,Functor.map_map] at sided
  refine EvalDistEq.trans ?_ sided
  apply _root_.EvalDistEq.bind_right
  intro s
  rw [show simulateQ (resolved (sha w) (fun k => (s k).getD none)) (P w) = _ from
    walletCollect_open (sha w) _ (choose w) T 0 [] world initial,Functor.map_map]
  exact shakeLaw s w

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1AdaptiveExample
import DeviceBinding.FourWalletModel
import DeviceBinding.SigningTarget

/-! # Simultaneous admission for distinct device keys

The model chooses a common domain for two vectors. As in FourWalletModel,
constant hash callbacks witness consistency only. The privacy comparison
itself is twoRegisteredHistories and admits arbitrary registered callbacks.
-/

namespace DeviceBinding.AcceptedTranscript.FourWallet

open G9 CanonicalFourSlot G2 G1 G1.Adaptive Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem simultaneousDomain (gen : SigGens BlsG1 6) (m₀ m₁ : Fin 6 → BLSScalar)
    (nz : gen.Q1 ≠ 0) : ∃ t, Bm gen t m₀ ≠ 0 ∧ Bm gen t m₁ ≠ 0 := by
  have unique (m : Fin 6 → BLSScalar) {a b : BLSScalar} (u : Bm gen a m = 0)
      (v : Bm gen b m = 0) : a = b := by
    have eq := u.trans v.symm
    unfold Bm at eq
    exact smul_left_injective BLSScalar nz (add_left_cancel (add_right_cancel eq))
  have distinct (m : Fin 6 → BLSScalar) {a b : BLSScalar} (ab : a ≠ b)
      (u : Bm gen a m = 0) : Bm gen b m ≠ 0 := fun v => ab (unique m u v)
  have both (m : Fin 6 → BLSScalar) : Bm gen 1 m ≠ 0 ∨ Bm gen 2 m ≠ 0 :=
    or_iff_not_imp_right.mpr fun h => distinct m (by decide : (2 : BLSScalar) ≠ 1) (not_not.mp h)
  by_cases a : Bm gen 0 m₀ = 0
  · rcases both m₁ with one | two
    · exact ⟨1, distinct m₀ (by decide) a, one⟩
    · exact ⟨2, distinct m₀ (by decide) a, two⟩
  by_cases b : Bm gen 0 m₁ = 0
  · rcases both m₀ with one | two
    · exact ⟨1, one, distinct m₁ (by decide) b⟩
    · exact ⟨2, two, distinct m₁ (by decide) b⟩
  exact ⟨0, a, b⟩

theorem distinctSignedMessages (d₀ d₁ : {s : P256Scalar // s ≠ 0}) (ne : d₀ ≠ d₁) :
    messages d₀ ≠ messages d₁ := by
  intro eq
  have a := (messages_canonical d₀).2
  have b := (messages_canonical d₁).2
  rw [eq] at a
  exact ne (Subtype.ext (smul_left_injective P256Scalar p256Generator_ne_zero
    (p256CanonicalCoordinates_injective (a.trans b.symm))))

/-- Under the same static BLS premises as the one-wallet model, two
different device vectors have simultaneous witnesses for the two-call
comparison. No per-request admission or history assumptions are inputs. -/
theorem twoDeviceHistoryModel (bp₁ : BlsG1) (bp₂ : BlsG2) (gen : SigGens BlsG1 6) (ped : PedGens BlsG1)
    (bpRead : readBlsG1 false (bytes pseudonymBasePointOctets) = some bp₁)
    (bp_ne : bp₂ ≠ 0)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • ped.Y1))
    (distinct : ((gen.Q1 :: List.ofFn gen.H).all (fun point => point != 0 && point != gen.P1)) = true ∧
      (gen.Q1 :: List.ofFn gen.H).Nodup)
    (d₀ d₁ : {s : P256Scalar // s ≠ 0}) (ne : d₀ ≠ d₁) :
    ∃ (p : Parameters) (e : BLSScalar),
      messages d₀ ≠ messages d₁ ∧ p.Signable d₀ e ∧ p.Signable d₁ e ∧
      ∀ (read : DisclosureScalarMap 6) (n : Bool → Nonce) (t : ByteArray)
        (a : FieldWord × Reply 4 cfg),
        let f := p.historyFamily read n
        let step := p.historyStep read n t
        let calls := [step, step]
        viewDistance (run (f.real (credential d₀ p.gen p.domain p.x e)) calls false (Parameters.oneCell t a))
          (run (f.real (credential d₁ p.gen p.domain p.x e)) calls false (Parameters.oneCell t a)) ≤
          2 * (callLoss step.fixedLoss 2 1 + callLoss step.fixedLoss 6 34) := by
  obtain ⟨base, _, e, he, den, _, _⟩ := signableModel bp₁ bp₂ gen ped bpRead bp_ne cyclic distinct
  have nz : base.gen.Q1 ≠ 0 := by
    have checked := List.all_eq_true.mp base.distinct.1 base.gen.Q1 List.mem_cons_self
    exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨domain, valid₀, valid₁⟩ := simultaneousDomain base.gen (messages d₀) (messages d₁) nz
  let p : Parameters := { base with
    domain := domain
    z := domain
    h2s := fun _ _ => some domain
    zRead := rfl
    domainRead := rfl }
  have ok₀ : p.Signable d₀ e := ⟨he, den, valid₀⟩
  have ok₁ : p.Signable d₁ e := ⟨he, den, valid₁⟩
  exact ⟨p, e, distinctSignedMessages d₀ d₁ ne, ok₀, ok₁,
    fun read n t a => p.twoRegisteredHistories read n d₀ d₁ e e ok₀ ok₁ t a⟩

end DeviceBinding.AcceptedTranscript.FourWallet

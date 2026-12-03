-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDevicePresentationPrivacy
import Socket.Proofs.Priv.ScalarSampling

/-! # The 48-octet core sampler of the vector BBS/device holder

The tape contains one scalar per prepared commitment and four complete BBS
attempts. Sampled but unused slots remain latent. The reduction bound uses
the established partial-row coupling for one scalar and applies to the
complete continuation, including its response and abort choices. -/

namespace DeviceBinding.BbsDeviceWordPrivacy

open OracleComp OracleSpec ENNReal MeasureTheory
open BbsDevicePresentationPrivacy BbsVectorPrivacy SharedCorePresentationPrivacy
open SharedBitLocalPrivacy SharedBitFSPrivacy

variable {F G G₂ H : Type} {hidden count : Nat}

abbrev AttemptIndex (hidden count : Nat) := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin hidden ⊕ Fin count
abbrev HolderIndex (hidden count : Nat) := Fin count ⊕ (Fin 4 × AttemptIndex hidden count)

/-- One opening per commitment; on each attempt two randomizers, three base
response masks, one per hidden message and one per committed position. -/
def scalarBudget (hidden count : Nat) : Nat := count + 4 * (hidden + count + 5)

theorem holderIndex_card : Fintype.card (HolderIndex hidden count) = scalarBudget hidden count := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, scalarBudget]
  omega

abbrev HolderTape (F : Type) (hidden count : Nat) := (Fin count → F) × List.Vector (AttemptTape F hidden count) 4

private def attemptTapeEquiv : AttemptTape F hidden count ≃ (AttemptIndex hidden count → F) where
  toFun t
    | .inl _ => t.1.1
    | .inr (.inl _) => t.1.2
    | .inr (.inr (.inl _)) => t.2.1
    | .inr (.inr (.inr (.inl _))) => t.2.2.1
    | .inr (.inr (.inr (.inr (.inl _)))) => t.2.2.2.1
    | .inr (.inr (.inr (.inr (.inr (.inl j))))) => t.2.2.2.2.1 j
    | .inr (.inr (.inr (.inr (.inr (.inr j))))) => t.2.2.2.2.2 j
  invFun v :=
    let r₁ := v (.inl ())
    let r₂ := v (.inr (.inl ()))
    let e := v (.inr (.inr (.inl ())))
    let z₁ := v (.inr (.inr (.inr (.inl ()))))
    let z₃ := v (.inr (.inr (.inr (.inr (.inl ())))))
    let m (j : Fin hidden) := v (.inr (.inr (.inr (.inr (.inr (.inl j))))))
    let o (j : Fin count) := v (.inr (.inr (.inr (.inr (.inr (.inr j))))))
    ((r₁, r₂), (e, z₁, z₃, m, o))
  left_inv t := by rfl
  right_inv v := by
    funext j
    rcases j with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | j | j <;> rfl

private def holderIndexEquivFn : ((Fin count → F) × (Fin 4 → AttemptTape F hidden count)) ≃ (HolderIndex hidden count → F) where
  toFun t
    | .inl i => t.1 i
    | .inr (a, j) => attemptTapeEquiv (t.2 a) j
  invFun v := (fun i => v (.inl i), fun a => attemptTapeEquiv.symm (fun j => v (.inr (a, j))))
  left_inv t := by simp
  right_inv v := by
    funext j
    rcases j with i | ⟨a, j⟩ <;> simp

private def vectorFnEquiv (A : Type) (n : ℕ) : List.Vector A n ≃ (Fin n → A) where
  toFun := List.Vector.get
  invFun := List.Vector.ofFn
  left_inv := List.Vector.ofFn_get
  right_inv := fun f => funext (List.Vector.get_ofFn f)

private def holderTapeEquiv : HolderTape F hidden count ≃ (HolderIndex hidden count → F) :=
  (Equiv.prodCongr (Equiv.refl _) (vectorFnEquiv _ _)).trans holderIndexEquivFn

private noncomputable def holderIndexFin : HolderIndex hidden count ≃ Fin (scalarBudget hidden count) :=
  Fintype.equivFinOfCardEq holderIndex_card

/-- Decode the whole exact-width scalar list in a fixed public coordinate order. -/
noncomputable def decodeHolderTape {r : Nat} [NeZero r] (codec : Fin r ≃ F)
    (xs : List (Fin r)) : HolderTape F hidden count :=
  holderTapeEquiv.symm (fun i => codec (xs.getD (holderIndexFin i).val 0))

-- The vector form and its list form denote the same independent draws.
private theorem uniformVector_toList {A : Type} [SampleableType A] (n : Nat) :
    (List.Vector.toList <$> ($ᵗ List.Vector A n)) =ᵈ OracleComp.replicate n ($ᵗ A) := by
  induction n with
  | zero =>
    simp only [OracleComp.replicate_zero]
    have h : (fun _ : List.Vector A 0 => ([] : List A)) = List.Vector.toList := by
      funext v
      exact (List.eq_nil_of_length_eq_zero (List.Vector.toList_length v)).symm
    rw [← h, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const _ _
  | succ n ih =>
    refine (EvalDistEq.map (SampleableType.evalDistEq_uniformSample_vector_succ (α := A) n)
      List.Vector.toList).trans ?_
    rw [OracleComp.replicate_succ_bind]
    simp only [map_bind, map_pure, List.Vector.toList_cons]
    refine EvalDistEq.bind_right ($ᵗ A : ProbComp A) fun a => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      using EvalDistEq.map ih (List.cons a)

private noncomputable def vectorHolderEquiv {r : Nat} (codec : Fin r ≃ F) :
    List.Vector (Fin r) (scalarBudget hidden count) ≃ HolderTape F hidden count :=
  let reindex := (Equiv.piCongrLeft (fun _ => Fin r) (holderIndexFin (hidden := hidden) (count := count))).symm
  let decorate : (HolderIndex hidden count → Fin r) ≃ (HolderIndex hidden count → F) := Equiv.piCongrRight (fun _ => codec)
  ((vectorFnEquiv _ _).trans reindex).trans (decorate.trans holderTapeEquiv.symm)

/-- Independent uniform list entries give the uniform full holder tape. -/
theorem decodeHolderTape_uniform {r : Nat} [NeZero r] [SampleableType F] (codec : Fin r ≃ F) :
    ((decodeHolderTape (hidden := hidden) (count := count) codec) <$>
      OracleComp.replicate (scalarBudget hidden count) ($ᵗ Fin r)) =ᵈ ($ᵗ HolderTape F hidden count) := by
  refine (EvalDistEq.map (uniformVector_toList (A := Fin r) (scalarBudget hidden count)).symm _).trans ?_
  rw [← comp_map]
  have h : decodeHolderTape (hidden := hidden) (count := count) codec ∘ List.Vector.toList = vectorHolderEquiv codec := by
    funext v
    change holderTapeEquiv.symm (fun i => codec (v.toList.getD (holderIndexFin i).val 0)) =
      holderTapeEquiv.symm (fun i => codec (v.get (holderIndexFin i)))
    apply congrArg holderTapeEquiv.symm
    funext i
    have hi : (holderIndexFin i).val < v.toList.length := by simp
    rw [List.Vector.get_eq_get_toList, ← List.getElem_eq_getD (h := hi) 0]
    rfl
  rw [h]
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective (vectorHolderEquiv codec).bijective

variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  [SampleableType F] [DecidableEq H]

/-- Replay the original commitment generation and BBS attempts using their
assigned tape fields. An identity commitment leaves before any attempt. -/
noncomputable def coreFromTape (s : Statement F G G₂ hidden count) (w : BbsVectorPrivacy.Witness F G hidden count)
    (encode : (Fin count → G) → Announcements G count → H) (cache : Socket.Cache H F)
    (tape : HolderTape F hidden count) : ProbComp (CoreState F G H hidden count) :=
  match acceptCommitments (commitments s.pedersen (w.messages ∘ s.indices) tape.1) with
  | none => pure none
  | some D => (fun b => some (D, b)) <$> proveFromTape { s with commitments := D.val }
      { w with openings := tape.1 } (encode D.val) tape.2.toList cache

omit [AddCommGroup G₂] [Module F G₂] in
/-- Uniform complete tapes give the original core law, including a BBS
failure immediately after an earlier commitment-preparation failure. -/
theorem coreFromTape_uniform (s : Statement F G G₂ hidden count) (w : BbsVectorPrivacy.Witness F G hidden count)
    (encode : (Fin count → G) → Announcements G count → H) (cache : Socket.Cache H F) :
    (($ᵗ HolderTape F hidden count) >>= coreFromTape s w encode cache) =ᵈ corePrefix s w encode cache := by
  unfold corePrefix withHolderOpenings
  rw [SampleableType.uniformSample_prod_eq_bind (Fin count → F) (List.Vector (AttemptTape F hidden count) 4), bind_assoc]
  refine EvalDistEq.bind_right ($ᵗ (Fin count → F) : ProbComp _) fun r => ?_
  simp only [bind_assoc, pure_bind, coreFromTape, Function.comp_def]
  cases hd : acceptCommitments (commitments s.pedersen (w.messages ∘ s.indices) r) with
  | none =>
    simp only [Function.comp_def] at hd
    rw [hd]
    exact OracleComp.EvalDistEq.bind_const ($ᵗ List.Vector (AttemptTape F hidden count) 4)
      (pure none : ProbComp (CoreState F G H hidden count))
  | some D =>
    simp only [Function.comp_def] at hd
    rw [hd]
    let run l := proveFromTape { s with commitments := D.val } { w with openings := r } (encode D.val) l cache
    have he := (uniformVector_toList (A := AttemptTape F hidden count) 4).bind_left run
    rw [bind_map_left] at he
    have hr := (he.trans (proveFromTape_uniform _ _ _ _ _)).map (fun b => some (D, b))
    rw [map_bind] at hr
    exact hr

/-- The modeled octet sampler supplies an independent word per scalar slot;
its residue is interpreted by the scalar codec before running the holder. -/
noncomputable def coreWordRun {r : Nat} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r))
    (s : Statement F G G₂ hidden count) (w : BbsVectorPrivacy.Witness F G hidden count)
    (encode : (Fin count → G) → Announcements G count → H) (cache : Socket.Cache H F) :
    ProbComp (CoreState F G H hidden count) := do
  let xs ← OracleComp.replicate (scalarBudget hidden count) draw
  coreFromTape s w encode cache (decodeHolderTape codec xs)

set_option exponentiation.threshold 512 in
omit [AddCommGroup G₂] [Module F G₂] in
/-- One uniform-field replacement term for each actual 48-octet draw in
the vector holder. Both success and failure include their actual cache law. -/
theorem core48octets_tv {r : Nat} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F)
    (s : Statement F G G₂ hidden count) (w : BbsVectorPrivacy.Witness F G hidden count)
    (encode : (Fin count → G) → Announcements G count → H) (cache : Socket.Cache H F) :
    letI : MeasurableSpace (CoreState F G H hidden count) := ⊤
    measureETVDist (coreWordRun codec (Socket.wordResidue <$> ($ᵗ Fin (2 ^ 384))) s w encode cache)
      (corePrefix s w encode cache) ≤ scalarBudget hidden count * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (CoreState F G H hidden count) := ⊤
  have he := (decodeHolderTape_uniform (hidden := hidden) (count := count) codec).bind_left
    (coreFromTape s w encode cache)
  rw [bind_map_left] at he
  have hw : coreWordRun codec ($ᵗ Fin r) s w encode cache =ᵈ corePrefix s w encode cache :=
    he.trans (coreFromTape_uniform s w encode cache)
  rw [← Socket.measureETVDist_congr EvalDistEq.rfl hw]
  exact Socket.wordResidue_48octetTape_tv r hr (scalarBudget hidden count)
    (fun xs => coreFromTape s w encode cache (decodeHolderTape codec xs))

section Composition

variable {G1 Tom : Type} {cfg : TransferConfig} {DeviceAddress : Type}
  [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq DeviceAddress]
  [SampleableType G1] [Module BLSScalar G₂]

private abbrev BbsState := CoreState BLSScalar G1 H hidden count
private abbrev DeviceCache (C : Context G1 Tom cfg) (Addr : Type) :=
  Socket.Cache Addr (RawDeviceAnswer C.stmt.commitments.length cfg.reps)

set_option exponentiation.threshold 512 in
private theorem blsOrder_le : blsOrder ≤ 2 ^ 256 := by decide

set_option exponentiation.threshold 512 in
/-- The presented holder using actual residue-reduced independent 48-octet
words for the shared commitments and the BBS retry tape has two scalar bias
terms, in addition to the device privacy losses. Earlier core failures
still skip the device. -/
theorem bbsDevice48octets_tv {Observed : Type} [MeasurableSpace Observed]
    (s : Statement BLSScalar G1 G₂ hidden count) (x : BLSScalar)
    (wl wr : BbsVectorPrivacy.Witness BLSScalar G1 hidden count)
    (hwl : Issued s x wl) (hwr : Issued s x wr)
    (cyclic : ∀ y : Nonzero G1, Function.Bijective (fun r : BLSScalar => r • y.val))
    (hY : s.pedersen.Y1 ≠ 0) (coreAddress : (Fin count → G1) → Announcements G1 count → H)
    (coreCache : Socket.Cache H BLSScalar)
    (ctx : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) → Context G1 Tom cfg)
    (deviceCache : ∀ a, DeviceCache (ctx a) DeviceAddress) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom DeviceAddress)
    (dl dr : ∀ a, SharedBitLocalPrivacy.Witness (ctx a)) (q : Nat)
    (hl : AdmittedHolder (beforeDeviceAfterCore ctx deviceCache) (corePrefix s wl coreAddress coreCache) dl q)
    (hr : AdmittedHolder (beforeDeviceAfterCore ctx deviceCache) (corePrefix s wr coreAddress coreCache) dr q)
    (observe : ∀ a, Option (Output G1 Tom DeviceAddress cfg (ctx a).stmt.commitments.length) → ProbComp Observed)
    (loss : ℝ≥0∞) (hLoss : ∀ a, coreAccepted a = true →
      rootLoss (ctx a) q + ((ctx a).cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) ≤ loss) :
    let run (w : BbsVectorPrivacy.Witness BLSScalar G1 hidden count) :=
      coreWordRun (ZMod.finEquiv blsOrder).toEquiv (Socket.wordResidue <$> ($ᵗ Fin (2 ^ 384))) s w coreAddress coreCache
    let bias := scalarBudget hidden count * (2 ^ 128 : ℝ≥0∞)⁻¹
    measureETVDist
      (realWithDevice (beforeDeviceAfterCore ctx deviceCache) hb enc (run wl) dl observe)
      (realWithDevice (beforeDeviceAfterCore ctx deviceCache) hb enc (run wr) dr observe) ≤
      bias + (loss + loss) + bias := by
  let P := beforeDeviceAfterCore ctx deviceCache
  let run (w : BbsVectorPrivacy.Witness BLSScalar G1 hidden count) :=
    coreWordRun (ZMod.finEquiv blsOrder).toEquiv (Socket.wordResidue <$> ($ᵗ Fin (2 ^ 384))) s w coreAddress coreCache
  let ideal w := corePrefix s w coreAddress coreCache
  let bias := scalarBudget hidden count * (2 ^ 128 : ℝ≥0∞)⁻¹
  let : MeasurableSpace (CoreState BLSScalar G1 H hidden count) := ⊤
  have first w (d : ∀ a, SharedBitLocalPrivacy.Witness (ctx a)) :
      measureETVDist (realWithDevice P hb enc (run w) d observe)
        (realWithDevice P hb enc (ideal w) d observe) ≤ bias := by
    unfold realWithDevice
    exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans
      (core48octets_tv blsOrder_le (ZMod.finEquiv blsOrder).toEquiv s w coreAddress coreCache)
  have hmid := bbsDevice_tv s x wl wr hwl hwr cyclic hY coreAddress coreCache ctx deviceCache hb enc dl dr q
    hl hr observe loss hLoss
  have hLeft := first wl dl
  have hRight := first wr dr
  rw [measureETVDist_comm] at hRight
  refine (measureETVDist_triangle _ (realWithDevice P hb enc (ideal wr) dr observe) _).trans (add_le_add ?_ hRight)
  exact (measureETVDist_triangle _ (realWithDevice P hb enc (ideal wl) dl observe) _).trans (add_le_add hLeft hmid)

set_option exponentiation.threshold 512 in
/-- The complete 48-octet BBS and device comparison with the actual
fresh-salt signer on both sides. Failed core states still skip the signer.
Each world contributes its own cutoff tail only where it calls the device. -/
theorem bbsDevice48octets_eventual_tv {Observed : Type} [MeasurableSpace Observed]
    (s : Statement BLSScalar G1 G₂ hidden count) (x : BLSScalar)
    (wl wr : BbsVectorPrivacy.Witness BLSScalar G1 hidden count)
    (hwl : Issued s x wl) (hwr : Issued s x wr)
    (cyclic : ∀ y : Nonzero G1, Function.Bijective (fun r : BLSScalar => r • y.val))
    (hY : s.pedersen.Y1 ≠ 0) (coreAddress : (Fin count → G1) → Announcements G1 count → H)
    (coreCache : Socket.Cache H BLSScalar)
    (ctx : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) → Context G1 Tom cfg)
    (deviceCache : ∀ a, DeviceCache (ctx a) DeviceAddress) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom DeviceAddress)
    (dl dr : ∀ a, SharedBitLocalPrivacy.Witness (ctx a)) (q : Nat)
    (hl : AdmittedHolder (beforeDeviceAfterCore ctx deviceCache) (corePrefix s wl coreAddress coreCache) dl q)
    (hr : AdmittedHolder (beforeDeviceAfterCore ctx deviceCache) (corePrefix s wr coreAddress coreCache) dr q)
    (observe : ∀ a, Option (Output G1 Tom DeviceAddress cfg (ctx a).stmt.commitments.length) → ProbComp Observed)
    (loss : ℝ≥0∞) (hLoss : ∀ a, coreAccepted a = true →
      rootLoss (ctx a) q + ((ctx a).cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) ≤ loss) :
    let run (w : BbsVectorPrivacy.Witness BLSScalar G1 hidden count) :=
      coreWordRun (ZMod.finEquiv blsOrder).toEquiv (Socket.wordResidue <$> ($ᵗ Fin (2 ^ 384))) s w coreAddress coreCache
    let bias := scalarBudget hidden count * (2 ^ 128 : ℝ≥0∞)⁻¹
    let P := beforeDeviceAfterCore ctx deviceCache
    ∀ (tailL tailR : ℝ≥0∞), HolderRetryBound P (run wl) dl tailL → HolderRetryBound P (run wr) dr tailR →
      (realWithEventualDevice P hb enc (run wl) dl observe).statEDist
        (realWithEventualDevice P hb enc (run wr) dr observe) ≤
        tailL + (bias + (loss + loss) + bias) + tailR := by
  dsimp only
  intro tailL tailR retryL retryR
  exact eventual_holders_tv_of_capped (beforeDeviceAfterCore ctx deviceCache) hb enc _ _ dl dr observe
    tailL _ tailR retryL retryR
    (bbsDevice48octets_tv s x wl wr hwl hwr cyclic hY coreAddress coreCache ctx deviceCache hb enc dl dr q
      hl hr observe loss hLoss)

end Composition

end DeviceBinding.BbsDeviceWordPrivacy

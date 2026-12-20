-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourRecovery
import Socket.Credential.Decoration

/-! # The original PS packet and its four checks

The holder returns the undecorated packet. Read each challenge on its
native logical address from the prover's own final table. Copying these
answers into the extractor's input preserves the original response law
even when the packet is rejected. -/

namespace DeviceBinding.PSFour.Setup

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}
variable [AddCommGroup Tom] [Module TomScalar Tom]
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Decor" => S.Output (profile := profile)

variable (base : {b : BlsG1 // b ≠ 0}) {Nonce : Type} (encode : Nonce → Octets)
local notation "X" => S.pair (profile := profile) e
local notation "B" => (S.binds encode)
local notation "J" => S.C.toConfig.signer e base

noncomputable def keys (o : S.Packet) : Fin 4 → Address GT L N D :=
  Fin.lastCases (.inr (S.codec.mixedHashIn o.message o.first)) (fun i =>
    translate ((S.C.setting e).hashOf i (o.scalar,fun _ => 0)))

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem scalarAddress (o : S.Packet) (a : Fin 3 → FieldWord) (i : Fin 3) :
    S.keys e o i.castSucc = translate ((S.C.setting e).hashOf i (o.scalar,a)) := by
  fin_cases i <;> rfl

theorem hash_read (o : S.Packet) (a : Fin 4 → Answer) (i : Fin 4) :
    (S.setting e).hashOf i (o,a) = S.keys e o i := by
  fin_cases i <;> rfl

abbrev Original (Nonce : Type) := PS.Secret BLSScalar L × List (Fin L → Msg) ×
  Nonce × S.Packet × (Fin 4 → Answer)
abbrev Trace (Nonce : Type) := PS.Secret BLSScalar L × List (Fin L → Msg) ×
  Nonce × Decor × (Fin 4 → Answer)

def forget (z : S.Trace (profile := profile) Nonce) : S.Original (profile := profile) Nonce :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2.1.1,z.2.2.2.2)

def duplicate (z : S.Original (profile := profile) Nonce) : S.Trace (profile := profile) Nonce :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2,z.2.2.2.2)

def AcceptsPacket (z : S.Original (profile := profile) Nonce) : Prop :=
  let o := z.2.2.2.1
  let a := z.2.2.2.2
  let c := fun i : Fin 3 => (a i.castSucc).1
  S.Coherent o ∧ o.scalar.issuer = PS.publicKey S.C.base z.1 ∧
  o.scalar.nonce.val = encode z.2.2.1 ∧
  (S.C.setting e).accepts (o.scalar,c) c = true ∧ S.deviceAccepts o (a 3)

theorem accepted_iff (z : S.Original (profile := profile) Nonce) :
    (X).Accepted B (S.duplicate z) ↔ S.AcceptsPacket e encode z := by
  constructor
  · rintro ⟨check,key,ns⟩
    obtain ⟨coh,_,firstThree,last⟩ := (S.accepts e _ _).mp check
    exact ⟨coh,key,((S.nonce e encode _ _).mp ns).1,firstThree,last⟩
  · rintro ⟨coh,key,nonce,firstThree,last⟩
    refine ⟨(S.accepts e _ _).mpr ⟨coh,rfl,firstThree,last⟩,key,
      (S.nonce e encode _ _).mpr ⟨nonce,?_⟩⟩
    exact coh.2.2.trans (congrArg some nonce)

variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
  (A : UnfAdv (Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc)
    BlsG1 BlsG1 Msg Nonce S.Packet (PS.Public BlsG2 L) L)
local notation "AD" => Decoration.client (S.keys e) A
local notation "Raw" => Decoration.play (S.pair (profile := profile) e)
  (S.C.toConfig.signer e base) (S.keys e) A

theorem exact_original :
    (X).onlineOriginal J AD = (S.duplicate <$> Raw) :=
  Decoration.original_law (X) J (S.keys e) A (S.hash_read e)

omit [AddCommGroup GT] [Module BLSScalar GT] [AddCommGroup Tom] [Module TomScalar Tom]
    [SampleableType Nonce] [DecidableEq (Address GT L N D)] in
private theorem copy_law {Y U W : Type} (c : ProbComp Y) (raw : ProbComp U)
    (f : Y → W) (dup : U → W) (drop : W → U)
    (inv : ∀ a, drop (dup a) = a) (h : f <$> c =ᵈ dup <$> raw) :
    (fun z => drop (f z)) <$> c =ᵈ raw ∧
      ∀ z ∈ support c, f z = dup (drop (f z)) := by
  constructor
  · have H := EvalDistEq.map h drop
    simp only [Functor.map_map, inv, id_map'] at H
    exact H
  · intro z hz
    have H : f z ∈ support (f <$> c) := by rw [support_map]; exact ⟨z,hz,rfl⟩
    rw [support_eq_of_evalDistEq h,support_map] at H
    obtain ⟨a,_,E⟩ := H
    rw [← E,inv]

theorem carry {Y : Type} (c : ProbComp Y)
    (f : Y → S.Trace (profile := profile) Nonce)
    (h : f <$> c =ᵈ (X).onlineOriginal J AD) :
    (fun z => S.forget (f z)) <$> c =ᵈ Raw ∧
    ∀ z ∈ support c, (X).Accepted B (f z) ↔ S.AcceptsPacket e encode (S.forget (f z)) := by
  rw [S.exact_original e base A] at h
  obtain ⟨marg,diag⟩ := copy_law c Raw f S.duplicate S.forget (fun _ => rfl) h
  refine ⟨marg,?_⟩
  intro z hz
  exact (diag z hz).symm ▸ S.accepted_iff e encode (S.forget (f z))

end DeviceBinding.PSFour.Setup

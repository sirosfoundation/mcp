-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmRecovery
import DeviceBinding.CredentialDevicePredicate
import DeviceBinding.CredentialDeviceReturned

/-! # Pointcheval–Sanders with three native verifiers

Only the credential gets a new structural address. DATE and the scoped
pseudonym retain their scalar payloads and registered domain separators.
The last entry uses the entire canonical device message and first message.
This is a typed logical experiment. It supplies no PS wire encoding. -/

namespace DeviceBinding.PSFour

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Setup (L N D k limbs : ℕ) (Msg Tom : Type) (cfg : TransferConfig) where
  C : PSDatePm.Config L N D k Msg
  codec : DeviceCanonicalCodecs BlsG1 Tom limbs cfg.reps N
  distinct : (List.ofFn codec.request.corePosition).Nodup
  admitted : ∀ M, C.admits M →
    IsDeviceEncoding cfg.bx (CredentialDevice.limbsOf codec C.pos (C.encode ∘ M))
  order : ∀ Q : P256Point, p256Order • Q = 0
  messageHash : ByteArray → P256Scalar
  G : Tom
  H : Tom
  digest : ByteArray → BindingDigest
  readNonce : codec.Stmt → Option Octets

abbrev Address (GT : Type) (L N D : ℕ) :=
  (PSDate.Core L N D × PSDate.First GT N D) ⊕ CanonicalFourSlot.Key

namespace Setup

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}

structure Packet where
  scalar : PSDatePm.Packet L N D k Msg
  message : S.codec.Stmt
  first : S.codec.First
  response : DeviceResponses limbs cfg.reps

def device : CanonicalDevicePort S.codec S.Packet :=
  ⟨Packet.message,Packet.first,Packet.response⟩

/-- All four entries refer to one commitment vector and envelope digest.
Read the nonce from the original message via the registered reader. -/
def Coherent (o : S.Packet) : Prop :=
  o.scalar.commitments = (DeviceCanonicalCodecs.Stmt.decoded S.codec o.message).coreCommitments ∧
  o.scalar.digest = S.digest (DeviceCanonicalCodecs.Stmt.decoded S.codec o.message).env ∧
  S.readNonce o.message = some o.scalar.nonce.val

noncomputable def check (o : S.Packet) : Bool := by
  classical
  exact decide (S.Coherent o)

theorem coherent (o : S.Packet) : S.check o = true ↔ S.Coherent o := by
  classical
  simp only [check,decide_eq_true_eq]

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
abbrev Output := S.Packet × (Fin 4 → Answer)
abbrev Statements : Fin 4 → Type := Fin.lastCases S.codec.Stmt S.C.family.Statements
abbrev Firsts (GT : Type) : Fin 4 → Type := Fin.lastCases S.codec.First (S.C.family.Firsts GT)
abbrev Proofs : Fin 4 → Type := Fin.lastCases
  (S.codec.CompactProof (profile := profile))
  (fun i => S.C.family.Proofs i × DeviceAnswer profile limbs cfg.reps cfg.bc)

local notation "Decor" => S.Output (profile := profile)

def scalar (o : Decor) : PSDatePm.Family.Decorated 2 (PSDatePm.Packet L N D k Msg) :=
  (o.1.scalar,fun i => (o.2 i.castSucc).1)

def translate {GT : Type} : PSDatePm.Address GT L N D → Address GT L N D
  | .inl x => .inl x
  | .inr (j,payload) => .inr (scalarKey j.succ payload)

theorem translate_injective {GT : Type} :
    Function.Injective (translate (GT := GT) (L := L) (N := N) (D := D)) := by
  rintro (a | ⟨i,x⟩) (b | ⟨j,y⟩) eq
  · exact congrArg Sum.inl (Sum.inl.inj eq)
  · cases eq
  · cases eq
  · have eq' : scalarKey i.succ x = scalarKey j.succ y := Sum.inr.inj eq
    have e := congrArg mixedAddressRole eq'
    rw [scalarKey_role,scalarKey_role] at e
    have ij : i = j := by
      have h := mixedAddress_identifies_slot _ _ _ _ e
      exact Fin.succ_injective _ (Fin.castSucc_injective _ h)
    subst j
    rw [scalarKey_inj _ eq']

theorem distinctDevice {GT : Type} (x : PSDatePm.Address GT L N D)
    (s : S.codec.Stmt) (a : S.codec.First) :
    translate x ≠ Sum.inr (S.codec.mixedHashIn s a) := by
  rcases x with _ | ⟨i,payload⟩
  · intro h
    cases h
  · exact fun h => CredentialDevice.separated S.codec s a i.succ payload (Sum.inr.inj h.symm)

variable [AddCommGroup Tom] [Module TomScalar Tom]
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

noncomputable def setting : StarSetting 4 S.Statements (S.Proofs (profile := profile))
    (S.Firsts GT) (Address GT L N D) Answer Decor where
  fs := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Statements,Proofs,Firsts,Fin.lastCases_last] using
        (S.codec.compactFS (profile := profile) S.order S.messageHash S.C.pg S.G S.H)
    · simpa only [Statements,Proofs,Firsts,Fin.lastCases_castSucc] using
        (compactFSWithPadding (Equiv.refl Answer) ((S.C.setting e).fs i))
  stmt := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Statements,Fin.lastCases_last] using (fun o : Decor => o.1.message)
    · simpa only [Statements,Fin.lastCases_castSucc] using
        (fun o : Decor => (S.C.setting e).stmt i (S.scalar o))
  proof := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Proofs,Fin.lastCases_last] using
        (fun o : Decor => CredentialDevice.body S.codec S.device o.1 (o.2 (Fin.last 3)))
    · simpa only [Proofs,Fin.lastCases_castSucc] using
        (fun o : Decor => ((S.C.setting e).proof i (S.scalar o),(o.2 i.castSucc).2))
  hashIn := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Statements,Firsts,Fin.lastCases_last] using
        (fun s a => (Sum.inr (S.codec.mixedHashIn s a) : Address GT L N D))
    · simpa only [Statements,Firsts,Fin.lastCases_castSucc] using
        (fun s a => translate ((S.C.setting e).hashIn i s a))
  hashIn_inj i := by
    fin_cases i
    · exact fun s a t b h => S.C.family.injective 0 s t a b (translate_injective h)
    · exact fun s a t b h => S.C.family.injective 1 s t a b (translate_injective h)
    · exact fun s a t b h => S.C.family.injective 2 s t a b (translate_injective h)
    · exact fun _ _ _ _ h => S.codec.mixedHashIn_inj (Sum.inr.inj h)
  ok o := S.check o.1

theorem scalarKeyAt (o : Decor) (i : Fin 3) :
    (S.setting e).hashOf i.castSucc o = translate ((S.C.setting e).hashOf i (S.scalar o)) := by
  fin_cases i <;> rfl

theorem deviceKeyAt (o : Decor) :
    (S.setting e).hashOf 3 o = .inr (S.codec.mixedHashIn o.1.message o.1.first) := rfl

theorem mult : HashMult (S.setting (profile := profile) e) 1 := by
  intro x
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o,hi⟩ j ⟨v,hj⟩
  have E := hi.trans hj.symm
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [S.scalarKeyAt e v j] at E
      exact False.elim (S.distinctDevice _ o.1.message o.1.first E.symm)
  | cast i =>
    rw [S.scalarKeyAt e o i] at E
    cases j using Fin.lastCases with
    | last => exact False.elim (S.distinctDevice _ v.1.message v.1.first E)
    | cast j =>
      rw [S.scalarKeyAt e v j] at E
      have h := congrArg PSDatePm.Family.tag (translate_injective E)
      exact congrArg Fin.castSucc ((S.C.family.tagged i _ _).symm.trans
        (h.trans (S.C.family.tagged j _ _)))

end Setup

end DeviceBinding.PSFour

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayAgreement
import DeviceBinding.SharedShaReplayTarget

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

theorem deviceMessage_not_b0 (statement nonce holderNonce : ByteArray) :
    readAuthenticationB0 (deviceMessageAddress statement nonce holderNonce) = none := by
  cases he : readAuthenticationB0 (deviceMessageAddress statement nonce holderNonce) with
  | none => rfl
  | some site => exact (deviceMessageAddress_ne_b0 statement nonce holderNonce site.2 site.1
      ((readAuthenticationB0_spec _ _ _).mp he).2).elim

theorem deviceMessage_ne_xmdBlock (statement nonce holderNonce : ByteArray)
    (hnonce : 16 ≤ nonce.size) (hholder : 32 ≤ holderNonce.size)
    (seed : Nat) (round : UInt8) (dst : ByteArray) (known : dst ∈ publicXmdTags) :
    deviceMessageAddress statement nonce holderNonce ≠ blockKey seed round dst := by
  intro he
  have hs := congrArg ByteArray.size he
  rw [deviceMessageAddress_size, blockKey_size] at hs
  have hblock := (registeredBlockSize known).1
  omega

/-- Physical addresses that can be changed by one of the registered challenge
routers. Arbitrary raw SHA queries may still read any of these addresses. -/
inductive ForkChallengeAddress (limbs reps : Nat) : ByteArray → Prop where
  | b0 (msg dst : ByteArray) (known : dst ∈ publicXmdTags) : ForkChallengeAddress limbs reps (b0Key msg dst)
  | block (seed : Nat) (round : UInt8) (dst : ByteArray) (known : dst ∈ publicXmdTags) :
      ForkChallengeAddress limbs reps (blockKey seed round dst)
  | binding (digest : BindingDigest) (tail : DeviceBindingTailBytes) : ForkChallengeAddress limbs reps (bindingAddress digest tail)
  | transfer (digest : BindingDigest) (j : Fin limbs) (t : Fin reps) : ForkChallengeAddress limbs reps (transferAddress digest j t)

theorem deviceMessage_not_forkChallenge {limbs reps : Nat} (statement nonce holderNonce : ByteArray)
    (hnonce : 16 ≤ nonce.size) (hholder : 32 ≤ holderNonce.size) :
    ¬ ForkChallengeAddress limbs reps (deviceMessageAddress statement nonce holderNonce) := by
  intro h
  generalize he : deviceMessageAddress statement nonce holderNonce = key at h
  cases h with
  | b0 msg dst _ => exact deviceMessageAddress_ne_b0 _ _ _ _ _ he
  | block seed round dst known => exact deviceMessage_ne_xmdBlock _ _ _ hnonce hholder seed round dst known he
  | binding digest tail => exact deviceMessageAddress_ne_binding _ _ _ digest tail he
  | transfer digest j t => exact deviceMessageAddress_ne_transfer _ _ _ digest j t he

/-- A fork whose changes are confined to registered challenge addresses keeps
the standardized device-message digest. The message's binding to the accepted
wire output is the separate framing/correspondence premise. -/
theorem deviceMessage_preserved {limbs reps : Nat} (statement nonce holderNonce : ByteArray)
    (hnonce : 16 ≤ nonce.size) (hholder : 32 ≤ holderNonce.size)
    (physical virtual : ByteArray → BindingDigest)
    (outside : ∀ key, ¬ ForkChallengeAddress limbs reps key → physical key = virtual key) :
    physical (deviceMessageAddress statement nonce holderNonce) = virtual (deviceMessageAddress statement nonce holderNonce) :=
  outside _ (deviceMessage_not_forkChallenge _ _ _ hnonce hholder)

/-- A standardized final target that has already been read at the immutable
digest passes the terminal test with the same virtual snapshot. -/
theorem deviceMessage_final_cached (targets : TargetKey → Word48) (physical : ByteArray → BindingDigest)
    (statement nonce holderNonce : ByteArray) (signature : Signing.Signature P256Scalar)
    (table : Cache) (log : SigningLog)
    (held : table (deviceMessageAddress statement nonce holderNonce) =
      some (physical (deviceMessageAddress statement nonce holderNonce))) :
    AlignedCandidateDigest targets physical (deviceMessageAddress statement nonce holderNonce, signature) table log :=
  fun _ => fixedTargetSha_cached _ _ _ _ _ (deviceMessage_not_b0 _ _ _) held

/-- A signing message from the logged prefix has its immutable digest in
any extension of the corresponding raw snapshot. For a direct-address
message, that read is the exact step required by reachable agreement. -/
theorem priorSigningRead_cached (classify : B0Classifier) (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (before fork : Cache) (log : SigningLog)
    (msg : ByteArray) (sig : Signing.Signature P256Scalar)
    (once : (msg, sig) ∈ log) (held : SigningLogHeld physical before log)
    (preserve : Extends before fork) (unmarked : classify msg = none) :
    fixedTargetSha classify targets msg fork = pure (some (physical msg), fork) :=
  fixedTargetSha_cached _ _ _ _ _ unmarked (preserve msg _ (held (msg, sig) once))

/-- An arbitrary-byte signing call can reach an unmarked cached message whose
virtual digest differs from the immutable digest. Such a node fails the
reachable agreement check, independently of its continuation. -/
theorem signingDisagreement_fails {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (secret : P256Scalar) (msg : ByteArray) (digest : BindingDigest)
    (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A)
    (terminal : A → Cache → SigningLog → Prop) (table : Cache) (log : SigningLog)
    (unmarked : classify msg = none) (held : table msg = some digest) (different : digest ≠ physical msg) :
    ¬ ReachableSignerAgreement classify targets physical secret terminal
      ((PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _) >>= next) table log := by
  intro h
  have hd := h.1
  rw [fixedTargetSha_cached classify targets msg table digest unmarked held] at hd
  exact different (Option.some.inj (congrArg Prod.fst ((OracleComp.pure_inj _ _).mp hd)))

/-- Binding addresses are valid byte-signer arguments. If such a cell is
changed by the virtual fork, forwarding a call at those bytes requires a
separate agreement argument. -/
theorem bindingSigningDisagreement_fails {A : Type} (targets : TargetKey → Word48)
    (physical : ByteArray → BindingDigest) (secret : P256Scalar) (digest virtual : BindingDigest)
    (tail : DeviceBindingTailBytes) (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A)
    (terminal : A → Cache → SigningLog → Prop) (table : Cache) (log : SigningLog)
    (held : table (bindingAddress digest tail) = some virtual)
    (different : virtual ≠ physical (bindingAddress digest tail)) :
    ¬ ReachableSignerAgreement readAuthenticationB0 targets physical secret terminal
      ((PublicPhysical.query (.inl (.inr (bindingAddress digest tail))) : OracleComp PublicPhysical _) >>= next) table log :=
  signingDisagreement_fails _ _ _ _ _ _ _ _ _ _ (binding_not_xmd digest tail) held different

end DeviceBinding.SharedShaReplay

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestPrefix
import DeviceBinding.AnonymousProducerEndpoint

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest controlled L width limbs : Nat} {G1 State Nonce : Type} [SampleableType Nonce]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)

abbrev SetupContext (schema : Schema L width limbs) (PK G1 Nonce State : Type) (honest controlled : Nat) :=
  Option (PublicPrefix schema PK G1 State honest controlled × Nonce × List PrefixHashRead)

/-- Registration, issuance, prefix query recording and the verifier nonce
precede the first wallet pass. No part of this setup reruns on a fork. -/
noncomputable def registeredSetup (pub : Fin honest → PublicKey) :
    OracleComp (WalletClient honest) (SetupContext schema I.PK G1 Nonce State honest controlled) := do
  let (prepared,reads) ← simulateQ mixedWalletPort (recordPrefix (publicPrefix I schema choose pre pub))
  match prepared with
  | none => pure none
  | some p =>
    let nonce ← simulateQ mixedWalletPort (liftComp ($ᵗ Nonce) MixedPublicReads)
    pure (some (p,nonce,reads))

/-- The selected original keeps successful signatures under their logical
bytes. The encoded challenger separately retains the actual physical labels. -/
noncomputable def registeredFirst (p : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs) :
    SetupContext schema I.PK G1 Nonce State honest controlled →
      OracleComp (WalletClient honest) (Option (Original schema I.PK Nonce G1 honest controlled))
  | none => pure none
  | some (st,n,_) => do
    let (wire,logs) ← walletCopy (wallet st.walletState n)
    let obs ← simulateQ Search.verifierPort (Search.observationRead read p st.issuerKey n wire)
    pure (some ⟨st.registry,st.issued,st.issuerKey,st.domain,p,n,obs.wire,obs.accepted,logs⟩)

theorem registeredFirst_prepared (p : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs) (pub : Fin honest → PublicKey) :
    (registeredSetup I schema choose pre pub >>= registeredFirst I schema wallet p read) =
      (fun z => z.map (fun x => x.1.original)) <$> prepareView I schema choose pre p read wallet pub := by
  unfold registeredSetup prepareView
  simp only [bind_assoc,map_bind]
  apply bind_congr
  rintro ⟨(_ | st),reads⟩
  · rfl
  · simp only [bind_assoc,map_bind,pure_bind]
    apply bind_congr
    intro n
    have same := congrArg walletCopy (indexedTapePass_originalWallet (wallet st.walletState n))
    have copy : (fun z => (z.1.1.1,z.2)) <$>
        walletCopy (indexedTapePass (wallet st.walletState n) (Rewinding.fixedTape.empty,fun _ => none)) =
        walletCopy (wallet st.walletState n) := by
      simpa only [walletCopy,simulateQ_map,StateT.run_map] using same
    simp only [registeredFirst]
    rw [← copy,bind_map_left]
    apply bind_congr
    rintro ⟨pass,logs⟩
    exact bind_congr fun obs => rfl

variable {B : Type}
local notation "Ctx" => SetupContext schema I.PK G1 Nonce State honest controlled
local notation "Orig" => Option (Original schema I.PK Nonce G1 honest controlled)

/-- This native public-key client may perform arbitrary adaptive digest-aware
work after the original credential, including all routed auxiliary passes.
The first retained credential has exactly the frozen experiment's distribution
with independently sampled keys, recorded pre-nonce reads, actual registered
reader, paid physical signing histories and both public tables. -/
theorem registeredAfter_original (p : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
    (next : (Fin honest → PublicKey) → Ctx → WalletView honest Orig → OracleComp (Requests honest) B) :
    (do let keys ← sampleHonestKeys honest
        let pub := honestPublicKey ∘ keys
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          ((fun z : (Orig × B) × Logs honest => z.1.1) <$> run keys (afterPrefix (replayAddress 0) (registeredSetup I schema choose pre pub)
            (registeredFirst I schema wallet p read) (next pub)) (fun _ => [])) (fun _ => none)) =ᵈ
      runOriginal I schema p read choose pre wallet := by
  unfold runOriginal
  rw [← prepareView_original I schema choose pre wallet p read,frozenSample_bind]
  apply _root_.EvalDistEq.bind_right
  intro keys
  refine (afterPrefix_baseOriginal keys _ _ _ (fun _ => [])).trans ?_
  rw [registeredFirst_prepared]
  let P := prepareView I schema choose pre p read wallet (honestPublicKey ∘ keys)
  let project : Option (IndexedReplayView schema I.PK Nonce State G1 honest controlled × List PrefixHashRead) → Orig :=
    fun z => z.map (fun x => x.1.original)
  have coupled := congrArg (fun Q => (fun z => project z.1) <$> Q)
    (clientProgram_coupling keys P (fun _ => []) (fun _ => none))
  have liftMap {X Y : Type} (f : X → Y) (Q : OracleComp MixedPublicReads X) :
      runMixedPublic (f <$> Q) (fun _ => none) = f <$> runMixedPublic Q (fun _ => none) := by
    rw [frozenMixed_projection,frozenMixed_projection,evalMixed_map,Functor.map_map,Functor.map_map]
  rw [liftMap]
  change _ =ᵈ (fun z => project z.1) <$> runMixedPublic (runWallet keys P (fun _ => [])) (fun _ => none)
  rw [coupled]
  simp only [P,project,clientProgram,localRun,run,Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]
  exact EvalDistEq.rfl

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning

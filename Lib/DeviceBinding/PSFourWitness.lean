-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourFrame
import DeviceBinding.PSFourVerifier

/-! # Interpret the actual four outputs on one issued PS vector

Erasing the last auxiliary witness leaves the previous public
PS, interval and pseudonym relation. To identify the verification
point in the fourth witness we also use the actual compatible sibling
and its exact opening list. -/

namespace DeviceBinding.PSFour.Setup

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}
variable [AddCommGroup Tom] [Module TomScalar Tom]
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Decor" => S.Output (profile := profile)

local notation "X" => S.pair (profile := profile) e
local notation "V" => S.setting (profile := profile) e
local notation "F" => S.frame (profile := profile) e
local notation "R" => S.relation (profile := profile) e
local notation "W" => Frame.CompositeWitness (S.frame (profile := profile) e)

def eraseDevice (w : W) : (S.C.pair e).frame.CompositeWitness where
  core := w.core
  blind := w.blind
  aux := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun u => nomatch u)) i
    · exact w.aux 0
    · exact w.aux 1

theorem scalarWitness (o : Decor) (w : W) (h : (F).PublicHolds R o w) :
    (S.C.pair e).frame.PublicHolds (S.C.relation e) (S.scalar o) (S.eraseDevice e w) := by
  refine ⟨S.C.shape e _ rfl,(S.C.sound e).wired _ rfl,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  intro i
  fin_cases i
  · exact h.2.2.2.2.2 0
  · exact h.2.2.2.2.2 1

theorem signedPredicates (o : Decor) (w : W) (h : (F).PublicHolds R o w) :
    PS.verify e S.C.base o.1.scalar.issuer w.core.values w.core.witness ∧
    S.C.date.lo ≤ (w.core.values (S.C.pos S.C.date.position)).val ∧
    (w.core.values (S.C.pos S.C.date.position)).val ≤ S.C.date.hi ∧
    S.C.polynomial w.core.values = o.1.scalar.nym :=
  S.C.signedPredicates e (S.scalar o) (S.eraseDevice e w) (S.scalarWitness e o w h)

def AtPoint (o : S.Packet) (m : Fin L → BLSScalar) (sig : Signing.Signature P256Scalar) : Prop :=
  CredentialDevice.verifiesAt (cfg := cfg) S.codec S.order S.messageHash o.message
    (signingTarget S.device o).presentedK
    (List.ofFn fun j => m (S.C.pos (S.codec.request.corePosition j))) sig

variable [DecidableEq Tom]

theorem returnedAt (o : Decor) (π : ∀ i, S.Proofs (profile := profile) i)
    (w : W) (M : Fin L → Msg)
    (adm : S.C.admits M) (values : w.core.values = S.C.encode ∘ M)
    (pairs : CompatPairs V (X).slots o π)
    (actual : (F).ExactReturns o ((X).core o (π 0)) ((X).read o π) w) :
    S.AtPoint o.1 w.core.values (w.aux 2) := by
  have good : IsDeviceEncoding cfg.bx (CredentialDevice.limbsOf S.codec S.C.pos w.core.values) :=
    values.symm ▸ S.admitted M adm
  exact CredentialDevice.returned S.codec S.device S.order S.messageHash S.C.pg S.G S.H
    S.C.pos o.1 (o.2 3) (π 3) w.core.values w.blind (w.aux 2)
    good (pairs 3) (actual.2.2 2)

abbrev Saved (Nonce : Type) :=
  (PS.Secret BLSScalar L × List (Fin L → Msg) × Nonce × Decor × (Fin 4 → Answer)) ×
    ExtOut Decor (S.Proofs (profile := profile))

variable {Nonce : Type} (encode : Nonce → Octets)
local notation "B" => (S.binds encode)

def Recovered (z : S.Saved (profile := profile) Nonce) : Prop :=
  let o := z.1.2.2.2.1
  let k := z.1.1
  let log := z.1.2.1
  S.Coherent o.1 ∧ o.2 = z.1.2.2.2.2 ∧
  o.1.scalar.issuer = PS.publicKey S.C.base k ∧
  o.1.scalar.nonce.val = encode z.1.2.2.1 ∧
  S.readNonce o.1.message = some (encode z.1.2.2.1) ∧
  ∃ (π : ∀ i, S.Proofs (profile := profile) i) (M : Fin L → Msg) (w : W),
    z.2 = some (o,π) ∧ CompatPairs V (X).slots o π ∧
    (X).witnessReading z.2 = some w ∧
    (F).ExactReturns o ((X).core o (π 0)) ((X).read o π) w ∧
    (F).PublicHolds R o w ∧ M ∈ log ∧ S.C.admits M ∧
    (F).scan log w.core.values = some M ∧ w.core.values = S.C.encode ∘ M ∧
    (∀ i, M (S.C.rev i) = o.1.scalar.disclosed i) ∧
    PS.verify e S.C.base (PS.publicKey S.C.base k) (S.C.encode ∘ M) w.core.witness ∧
    S.C.date.lo ≤ (S.C.encode (M (S.C.pos S.C.date.position))).val ∧
    (S.C.encode (M (S.C.pos S.C.date.position))).val ≤ S.C.date.hi ∧
    S.C.polynomial (S.C.encode ∘ M) = o.1.scalar.nym ∧
    S.AtPoint o.1 (S.C.encode ∘ M) (w.aux 2)

variable [DecidableEq (MixedChallenge profile limbs cfg.reps cfg.bc)]
theorem decoded {z : S.Saved (profile := profile) Nonce}
    (acc : (X).Accepted B z.1) (cert : (X).Certified B z) :
    S.Recovered e encode z := by
  obtain ⟨coh,ans⟩ := S.answers e _ _ acc.1
  obtain ⟨n,dn⟩ := (S.nonce e encode _ _).mp acc.2.2
  have key : z.1.2.2.2.1.1.scalar.issuer = PS.publicKey S.C.base z.1.1 := acc.2.1
  obtain ⟨π,w,M,someπ,read,actual,holds,scan,mem,adm,values,raw⟩ :=
    (X).certified_explains R (S.sound e) (S.implements e) (S.shape e) B cert
  obtain ⟨o,π',ext,_,_,hp⟩ := cert.1
  have eq := Option.some.inj (someπ.symm.trans ext)
  obtain ⟨ho,hpi⟩ := Prod.mk.inj eq.symm
  subst o
  subst π'
  change w.core.values = S.C.encode ∘ M at values
  have signed := S.signedPredicates e _ w holds
  have dev := S.returnedAt e _ π w M adm values hp actual
  rw [key,values] at signed
  rw [values] at dev
  refine ⟨coh,ans,key,n,dn,π,M,w,someπ,hp,read,actual,holds,mem,adm,scan,values,
    ?_,signed.1,signed.2.1,signed.2.2.1,signed.2.2.2,dev⟩
  intro i
  exact raw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

end DeviceBinding.PSFour.Setup

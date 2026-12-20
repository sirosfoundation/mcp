-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateRecomputed
import DeviceBinding.DateComparison
import DeviceBinding.DatePmEligible
import DeviceBinding.PSDateOriginal

/-! # A two-slot typed request with an issuer-dependent context

Use the ordered six-message fixture's two commitments, disclosure,
DATE and issuer policy. Install the two-slot verifiers only. Each
application uses a fixed public key in its context, and recomputes
the digest from the header and both commitments. The distinct labels
and key lists are a typed test, not a credential wire format. The hash
is a public function, with no collision or independence assumption. -/

namespace DeviceBinding.DateComparison.Six
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy AnonymousEnrollment
open OracleComp OracleSpec ENNReal DatePm.Ordered

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev VectorKey := PS.Public BlsG2 6
abbrev Record := Fin 6 → BLSScalar
abbrev Points := Fin 2 → BlsG1

def contextBbs (k : BlsG2) : Octets :=
  0x42 :: (octets "DATE/1".toUTF8 ++ issuerKey k)

def contextPs (k : VectorKey) : Octets :=
  0x50 :: (octets "DATE/1".toUTF8 ++ issuerKey k.1 ++
    (List.ofFn k.2).flatMap issuerKey)

def digestAt (h : ByteArray → BindingDigest) (context : Octets)
    (nonce : PluginNonce) (v : Points) :=
  h (bytes (framePresentationHeader nonce.val context ++ frameBlsCorePointWords v))

/-- The selected key is already in the registered context. -/
def recipeBbs (h : ByteArray → BindingDigest) : BbsDate.Config.Single.Recipe 2 :=
  fun _ => digestAt h

def recipePs (h : ByteArray → BindingDigest) :
    VectorKey → Octets → PluginNonce → Points → BindingDigest :=
  fun _ => digestAt h

variable (p : Parameters) (n : Nonce) (k : VectorKey)

noncomputable def bb : BbsDate.Config 6 2 BLSScalar :=
  {(DatePm.Ordered.bbs p n).toConfig with context := contextBbs (DatePm.Ordered.bbs p n).issuer.point}

def pp : PSDate.Config 6 2 1 BLSScalar :=
  {(DatePm.Ordered.ps p).toConfig with context := contextPs k}

theorem registration :
    SameConfig (bb p n) (pp p k) ∧
    (bb p n).setup.domainAt (bb p n).issuer.point = some p.domain ∧
    (bb p n).context = contextBbs (bb p n).issuer.point ∧
    (pp p k).context = contextPs k ∧ (bb p n).context ≠ (pp p k).context ∧
    (bb p n).indexes (bb p n).date.position = 1 ∧ (pp p k).pos (pp p k).date.position = 1 := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,p.domainRead,rfl,rfl,?_,rfl,rfl⟩
  exact fun eq => (by decide : (0x42 : UInt8) ≠ 0x50) (List.cons.inj eq).1

variable (M : Record) (a : BlsG1) (c : BLSScalar) (d : BindingDigest)

noncomputable def input : (bb p n).Single 5 :=
  let u := single p n M d
  ⟨u.nonce,u.digest,u.disclosed,u.visible,u.stmt,u.cyclic⟩

noncomputable def layout (v : Points) : ((input p n M d).install v).Registered := by
  let old := registered p n M d v
  refine ⟨fun z => ?_,old.bp,old.pk,old.raw,old.nodup,old.hidden⟩
  let h := old.layout z
  exact ⟨h.hidden,h.enumeration,h.positions,h.committed,h.generators,h.visible,h.pedersen,
    h.commitments,h.ordered,h.bound,h.count,h.countBound⟩

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

def Ready (M : Record) (a : BlsG1) (c : BLSScalar) : Prop :=
  (bb p n).admits M ∧ (pp p k).admits M ∧
  checkedBbsSign p.gen p.domain p.x c M = some (a,c) ∧
  (input p n M d).Eligible (witness p n M a c) p.x ∧
  (pp p k).date.lo ≤ (M 1).val ∧ (M 1).val ≤ (pp p k).date.hi

theorem feasible_inputs :
    ∃ (M : Record) (a : BlsG1) (c : BLSScalar),
      M 1 = 1 ∧ M 2 ≠ M 1 ∧ ∀ k d, Ready p n k d M a c := by
  obtain ⟨m,A,t,diff,one,ok,adm,nz,_,num,signed,eq⟩ := feasible p n
  refine ⟨m,A,t,one,diff,fun k d => ⟨adm,ok.admits,signed,?_,ok.lo,ok.hi⟩⟩
  have E := eligible p n m d A t ok nz num eq
  exact ⟨E.issued,E.pedersen,E.lo,E.hi⟩

theorem signed_ps (sk : PS.Secret BLSScalar 6) (u : BLSScalarˣ)
    (ok : Ready p n (PS.publicKey p.bp₂ sk) d M a c) :
    let C := pp p (PS.publicKey p.bp₂ sk)
    let w := C.issuedHolder base M sk u
    w.key = PS.publicKey p.bp₂ sk ∧ C.context = contextPs w.key ∧ C.Valid w e :=
  ⟨rfl,rfl,(pp p (PS.publicKey p.bp₂ sk)).issuedValid e base M ok.2.2.2.2.1 ok.2.2.2.2.2 sk u⟩

end DeviceBinding.DateComparison.Six

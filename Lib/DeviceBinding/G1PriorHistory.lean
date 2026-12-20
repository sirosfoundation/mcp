-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredPrivacy

/-! One shared-bit presentation after a finite history of logical mixed queries.
The history may have arbitrary answers. The wallet coins are drawn afterwards.
The simulator uses only public inputs, the issuer exponent and the given table.
All initial answers, including their unused coordinates, remain observable. -/
namespace DeviceBinding.AcceptedTranscript.G1

open G9 G2 CanonicalFourSlot Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

structure PriorAddresses where
  bbs : Finset ByteArray
  date : Finset ByteArray
  nym : Finset ByteArray
  device : List LogicalDeviceKey

variable {Device : Type}

/-- The four per-slot charges use only the occupied keys in that slot.
An overestimate is allowed, including duplicates in the device list. -/
structure PriorAddresses.Covers (prior : PriorAddresses)
    (start : Cache Key (FieldWord × Device)) : Prop where
  bbs : CoversScalarSlot 0 prior.bbs start
  date : CoversScalarSlot 1 prior.date start
  nym : CoversScalarSlot 2 prior.nym start
  device : ∀ a, (start (.inr a)).isSome → a ∈ prior.device

def ExtendsTable (start finish : Cache Key (FieldWord × Device)) : Prop :=
  ∀ key reply, start key = some reply → finish key = some reply

def keepHistory {A : Type} (start : Cache Key (FieldWord × Device))
    (out : A × Cache Key (FieldWord × Device)) : A × Cache Key (FieldWord × Device) :=
  (out.1, fun key => match start key with
    | some old => some old
    | none => out.2 key)

theorem keepHistory_extends {A : Type} (start : Cache Key (FieldWord × Device))
    (out : A × Cache Key (FieldWord × Device)) :
    ExtendsTable start (keepHistory start out).2 := by
  intro key reply hit
  simp [keepHistory, hit]

theorem keepHistory_eq {A : Type} (start : Cache Key (FieldWord × Device))
    (out : A × Cache Key (FieldWord × Device)) (ext : ExtendsTable start out.2) :
    keepHistory start out = out := by
  refine Prod.ext rfl (funext fun key => ?_)
  cases hit : start key with
  | none => simp [keepHistory, hit]
  | some a => simp [keepHistory, hit, ext key a hit]

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)

namespace PublicParameters

private abbrev position := (atNonce base ctx.request.nonce).bbsPortRequest.indexes

def transportTable {n : Nat} {cfg : TransferConfig} (count : n = limbs)
    (start : MixedTable limbs cfg) : MixedTable n cfg := count.symm ▸ start

noncomputable def priorRealNext (start : MixedTable limbs base.transfer) (w : PrivateCredential L) :
    Option ((Fin N → BlsG1) × (Fin N → BLSScalar)) → ProbComp (WireObservation limbs base.transfer)
  | none => pure (none, start)
  | some (D,r) =>
    let h := pub.holder w r D
    let eq := ctx.deviceContext_length D pub.deviceCap pub.transferSets pub.digest
    wireProjection ctx h.pseudonymStatement.nym eq <$>
      (registeredReal h).run (transportTable eq start)

noncomputable def priorSimBytes (start : MixedTable limbs base.transfer)
    (p : RegisteredStagePublic L N U k TomPoint base.transfer)
    (x : BLSScalar) : ProbComp (WireObservation limbs base.transfer) := by
  classical
  exact if count : p.deviceContext.stmt.commitments.length = limbs then
    wireProjection ctx pub.nym count <$> (p.sim p.bbsBase x).run (transportTable count start)
  else pure (none, start)

noncomputable def priorSimNext (start : MixedTable limbs base.transfer) (x : BLSScalar) :
    Option (Fin N → BlsG1) → ProbComp (WireObservation limbs base.transfer)
  | none => pure (none, start)
  | some D => pub.priorSimBytes start (pub.stages D) x

noncomputable def walletAfter (start : MixedTable limbs base.transfer) (w : PrivateCredential L) :
    ProbComp (WireObservation limbs base.transfer) :=
  holderPreparationWide base.pedersen w.messages (position (ctx := ctx)) (pub.priorRealNext start w)

noncomputable def simulatorAfter (start : MixedTable limbs base.transfer) (x : BLSScalar) :
    ProbComp (WireObservation limbs base.transfer) :=
  keepHistory start <$> publicPreparation base.pedersen (pub.priorSimNext start x)

theorem simulatorAfter_extends (start : MixedTable limbs base.transfer) (x : BLSScalar)
    {out} (ho : out ∈ support (pub.simulatorAfter start x)) : ExtendsTable start out.2 := by
  rw [simulatorAfter, support_map] at ho
  obtain ⟨z, _, rfl⟩ := ho
  exact keepHistory_extends start z

end PublicParameters
end DeviceBinding.AcceptedTranscript.G1

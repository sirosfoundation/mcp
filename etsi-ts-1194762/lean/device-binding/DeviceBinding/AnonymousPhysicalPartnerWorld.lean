-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayWordPoolLaw
import DeviceBinding.AnonymousSearchMatchedLoss
import DeviceBinding.AnonymousRegisteredRawProjection

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.AuxiliaryTransfer (joined)
open Search (PartnerCoins)
variable {n reps T U V : Nat}

def trialCell (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) :
    PoolIndex reps T U V → BindingDigest
  | .inl (i,t) => xs.1 i t
  | .inr (.inl i) => xs.2 i
  | .inr (.inr i) => ys i

/-- Fill the physical base and trial addresses from a common logical table.
Outside values are supplied once. Only evaluation on the embedded addresses
is relevant to the replay program. -/
noncomputable def physicalPartnerTable (base outside : ByteArray → BindingDigest)
    (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) : ByteArray → BindingDigest :=
  Function.extend (basePoolEmbedding reps T U V) (Sum.elim base (trialCell xs ys)) outside

theorem physicalPartnerTable_cells (base outside : ByteArray → BindingDigest)
    (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) (k : ByteArray ⊕ PoolIndex reps T U V) :
    physicalPartnerTable base outside xs ys (basePoolEmbedding reps T U V k) =
      Sum.elim base (trialCell xs ys) k := by
  apply (basePoolEmbedding reps T U V).injective.extend_apply

theorem physicalPartnerTable_base (base outside : ByteArray → BindingDigest)
    (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) :
    physicalPartnerTable base outside xs ys ∘ replayAddress 0 = base := by
  funext k
  exact physicalPartnerTable_cells base outside xs ys (.inl k)

theorem physicalPartnerTable_transfer (base outside : ByteArray → BindingDigest)
    (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) (i : Fin T) (t : Fin reps) :
    physicalPartnerTable base outside xs ys (poolKey 0 i t) = xs.1 i t :=
  physicalPartnerTable_cells base outside xs ys (.inr (.inl (i,t)))

theorem physicalPartnerTable_field (base outside : ByteArray → BindingDigest)
    (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) (i : Fin U) :
    physicalPartnerTable base outside xs ys (poolKey 1 i 0) = xs.2 i :=
  physicalPartnerTable_cells base outside xs ys (.inr (.inr (.inl i)))

theorem physicalPartnerTable_bbs (base outside : ByteArray → BindingDigest)
    (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) (i : Fin V) :
    physicalPartnerTable base outside xs ys (poolKey 2 i 0) = ys i :=
  physicalPartnerTable_cells base outside xs ys (.inr (.inr (.inr i)))

end DeviceBinding.AnonymousEnrollment

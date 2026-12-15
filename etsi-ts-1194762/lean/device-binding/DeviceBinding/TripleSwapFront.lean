-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleObserved
import DeviceBinding.DatePrivacyTransfer

namespace DeviceBinding.TripleProfile.Swap
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record Points VectorKey)
open BbsDatePm.Config (cache empty)
open Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

/-! Each release retains both commitments, both responses and the
two full field words. On PM failure the intermediate law returns none.
The outer option marks a missing observation in the old wallet. -/

abbrev Installed := PSDatePm.Config 6 2 1 2 BLSScalar
abbrev Mask := Pseudonym.Openings BLSScalar 2
abbrev Coins := Fin 2 → BLSScalar
abbrev Day := PSDate.Privacy.RawDate × FieldWord
abbrev Atom := Points × Day × Mask × FieldWord
abbrev Front := Option Atom
abbrev Old := BbsDatePm.Config.View 6 2 2 BLSScalar

def extract (z : Old) : Option Front := do
  let o ← z.1
  pure (some (o.1.statement.fields.commitments, (o.1.dateProof,o.2 1), o.1.pmProof.2, o.2 2))

def project (z : Option BReport) : Option Front := do
  let (_,r) ← z
  let o ← r.1.1
  pure (some (o.1.statement.fields.commitments, (o.1.dateProof,o.2 1), o.1.pmProof.2, o.2 2))

variable (C : Installed) (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Record) (q : PluginNonce)

def actual (r : Coins) : Points := PS.commitments C.pg C.pos M r
def seeds (r : Coins) : Mask :=
  fun i => (M (C.pos (C.pm.positions i)),r (C.pm.positions i))

noncomputable def lastReal (r : Coins) (d : Day) : ProbComp Front := do
  let m ← $ᵗ Mask
  let c ← $ᵗ FieldWord
  pure (if C.keep m then some (actual C M r,d,
    Pseudonym.responseShift (scalarAnswer c) (seeds C M r) m,c) else none)

noncomputable def dayReal (r : Coins) :=
  PSDate.Privacy.date C.date C.pg ⟨actual C M r C.date.position,0,q⟩ cyclic
    (M (C.pos C.date.position),r C.date.position)

noncomputable def real : ProbComp Front := do
  let r ← $ᵗ Coins
  let d ← dayReal C cyclic M q r
  lastReal C M r d

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def lastModel (ny : BlsG1) (v : Points) (d : Day) : ProbComp Front :=
  PMDirect.mix BLSScalar none (do
    let c ← $ᵗ FieldWord
    let m ← $ᵗ PMDirect.Coins BLSScalar 2
    let st := C.pm.native ⟨v ∘ C.pm.positions,ny,0,q⟩
    pure (some (v,d,PMDirect.publicResponse st (by decide) (scalarAnswer c) m,c)))

noncomputable def model (ny : BlsG1) : ProbComp Front := do
  let r ← $ᵗ Coins
  let v := fun j => r j • C.pg.Y1
  let d ← PSDate.Privacy.dateSimulator C.date C.pg ⟨v C.date.position,0,q⟩ cyclic
  lastModel C q ny v d

theorem overlap (p : Parameters) (n : Nonce) (k : VectorKey) :
    let B := left p n
    let P := right p k
    (B.indexes ∘ B.pm.positions = ![2,1]) ∧ (P.pos ∘ P.pm.positions = ![2,1]) ∧
    B.date.position = B.pm.positions 1 ∧ P.date.position = P.pm.positions 1 := by
  refine ⟨?_,?_,rfl,rfl⟩ <;> funext j <;> fin_cases j <;> rfl

end DeviceBinding.TripleProfile.Swap

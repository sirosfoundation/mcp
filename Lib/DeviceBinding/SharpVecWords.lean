-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecPublicPoints
import DeviceBinding.SharpVecWallet
import DeviceBinding.SharpPrivacyWords

/-! Local simulation given a fixed triple of unreduced words.
The predicate receives the actual selected commitment of the full
vector. Its DATE payload is unchanged. The simulation requires the
public disclosures and computes the digest on this same vector. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec OracleComp OracleSpec
open SharpDate (Tape DateProof produce)
open SharpDate.Privacy.Supplied (per_label labelled)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {L N D : ℕ}

section Date
variable (d : DateRangePortConfig N) (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (cycle : Function.Bijective (fun z : BLSScalar => z • pg.Y1))
    (op : BLSScalar × BLSScalar)

def dateReal (c : FieldWord) : ProbComp DateProof := do
  let t ← $ᵗ Tape d
  pure (produce d pg s cycle op t c)

def datePublic (c : FieldWord) : ProbComp DateProof := do
  let t ← $ᵗ Tape d
  pure (PSDate.Privacy.fakeDate d pg s cycle (scalarAnswer c) t)

theorem date_fixed (rel : DateRange.Related (dateModel d pg s cycle) (dateWitness d op))
    (c : FieldWord) : dateReal d pg s cycle op c =ᵈ datePublic d pg s cycle c := by
  refine per_label (dateReal d pg s cycle op) (datePublic d pg s cycle) ?_ c
  have E := TaggedDate.simulation d pg s cycle op (fun a => a) rel
  have swap := EvalDistEq.bind_bind_swap ($ᵗ Tape d) ($ᵗ FieldWord)
    (fun t reply => pure (produce d pg s cycle op t reply,reply))
  simp only [labelled,dateReal,datePublic,map_bind,map_pure]
  exact swap.symm.trans E

end Date

structure CoreView (L N : ℕ) where
  holder : Credential.BbsSharp.HolderProof BLSScalar
  validity : Proof BLSScalar L N
  holderWord : FieldWord
  validityWord : FieldWord

def pack (h : Credential.BbsSharp.HolderProof BLSScalar) (challenge : BLSScalar)
    (v : Secrets BLSScalar L N) (a b : FieldWord) : CoreView L N :=
  ⟨h,⟨challenge,v⟩,a,b⟩

structure Extended (L N D : ℕ) where
  packet : Packet L N D
  holderWord : FieldWord
  validityWord : FieldWord
  dateWord : FieldWord

def assemble (v : Points BlsG1 N) (seen : Fin D → BLSScalar) (u : CoreView L N)
    (date : DateProof) (c : FieldWord) : Extended L N D :=
  ⟨⟨v,seen,u.holder,u.validity,date⟩,u.holderWord,u.validityWord,c⟩

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (rho : Fin N → BLSScalar) (t : Honest.Coins L N)

def localSim (seen : Fin D → BLSScalar) (v : Points BlsG1 N) (a b c : FieldWord) :
    ProbComp (Extended L N D) := do
  let mask ← $ᵗ (Secrets BLSScalar L N)
  let h ← $ᵗ BLSScalar
  let date ← datePublic p.date p.bases.pg (front p n hash v seen).dateView cyclic c
  pure (assemble v seen (corePublic pack a b mask h) date c)

def atWords (a b c : FieldWord) : ProbComp (Extended L N D) := do
  let mask ← $ᵗ (Secrets BLSScalar L N)
  let h ← $ᵗ BLSScalar
  let board ← $ᵗ Tape p.date
  let r : Honest.Draw p := ⟨⟨t.r₁,t.r₂,t.shift,mask,h⟩,rho,board⟩
  pure ⟨Honest.answer p n hash cyclic w r a b c,a,b,c⟩

theorem local_law (lo : p.date.lo ≤ (Honest.selected p w.value).val)
    (hi : (Honest.selected p w.value).val ≤ p.date.hi) (a b c : FieldWord) :
    atWords p n hash cyclic w rho t a b c =ᵈ
      localSim p n hash cyclic (revealed p w) (Honest.walletPoints p.bases p.layout w t rho) a b c := by
  let v := Honest.walletPoints p.bases p.layout w t rho
  let date := (front p n hash v (revealed p w)).dateView
  let op := (Honest.selected p w.value,rho p.date.position)
  have rel := dateWitness_related p.date p.bases.pg date cyclic op rfl lo hi
  have H := shifted pack (w.holder + t.shift) (Honest.secrets w t rho) a b
  let f := fun y : CoreView L N => fun proof : DateProof => assemble v (revealed p w) y proof c
  have E := H.bind (f := fun y => f y <$> dateReal p.date p.bases.pg date cyclic op c)
    (g := fun y => f y <$> datePublic p.date p.bases.pg date cyclic c)
    (fun y => (date_fixed p.date p.bases.pg date cyclic op rel c).map (f y))
  simp only [dateReal,datePublic,map_bind,map_pure,bind_assoc,pure_bind] at E
  simp only [atWords,localSim,datePublic,bind_assoc,pure_bind]
  exact E

end DeviceBinding.SharpVec.Privacy

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgePublicPrice

/-! Read back the three raw words of the released original. The
initial table is used for detecting prior contact, the final table
for replies. On a stop the public reader returns no words, even
though the analysis may have queried the placeholder packet. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}

def visibleWords (hash : Digest) (v : Ordinary Raw) : Option Replay.Words :=
  let a := v.2.2.2.2
  match a.outcome.1,a.outcome.2.1.1 with
  | some n,some o =>
    some (Honest.total a.outcome.2.1.2 ∘ Honest.readQueries a.params a.request n hash o)
  | _,_ => none

def finalLookup (hash : Digest) (v : Ordinary Raw) (j : Fin 3) : Option FieldWord :=
  let a := v.2.2.2.2
  match a.outcome.1,a.outcome.2.1.1 with
  | some n,some o => a.outcome.2.1.2 (Honest.readQueries a.params a.request n hash o j)
  | _,_ => none

theorem contact_priceInputs (hash : Digest) (v : Ordinary Raw) :
    contactBit hash v ↔ ∃ old, priceInputs hash v = some old ∧ ∃ j, (old j).isSome := by
  cases h : v.2.2.2.2.outcome.1 <;> cases u : v.2.2.2.2.outcome.2.1.1 <;>
    simp [contactBit,priceInputs,h,u]

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (words : List FieldWord) (prior : Honest.Table) (σ : Signature)
    (k : BLSScalarˣ) (log : Online.Log Raw) (tag : Replay.Nonce32) (o : Replay.Decor)

local notation "p" => R.parameters k
local notation "d" => r.range (p)
local notation "n" => Replay.nonce32 tag
local notation "Seen" => observe r (inspect r (R,((words,some σ),prior),k,log,tag,o))
local notation "Old" => (prior ∘ Replay.key (p) (d) (n) r.hash (Prod.fst o))
local notation "Refusal" => observe r (inspect r (R,((words,none),prior),k,log,tag,o))

theorem contactBit_signed :
    contactBit r.hash Seen ↔ live o.1 ∧ ∃ j, (Old j).isSome := by
  rw [contact_priceInputs,priceInputs_signed]
  by_cases on : live o.1 <;> simp [on]

theorem releaseBit_signed : releaseBit Seen = live o.1 := by
  by_cases on : live o.1 <;>
    simp [releaseBit,observe,inspect,shown,Online.attach,fromTrial,publish,Privacy.view,
      decode,on,Honest.restore]

private theorem decoded_cells (j : Fin 3) :
    (Honest.restore (p) (d) (n) r.hash prior o).2
      (Honest.readQueries (p) (d) (n) r.hash o.1 j) = some (o.2 j) := by
  let q := Replay.key (p) (d) (n) r.hash o.1
  have addr : Honest.readQueries (p) (d) (n) r.hash o.1 = q := by
    funext a
    fin_cases a <;> rfl
  rw [addr]
  change Honest.updateThree prior q o.2 (q j) = some (o.2 j)
  have inj := Replay.key_injective (p) (d) (n) r.hash o.1
  change Function.Injective q at inj
  fin_cases j <;> simp [Honest.updateThree,inj.eq_iff]

theorem visibleWords_signed :
    visibleWords r.hash Seen = if live o.1 then some o.2 else none := by
  have raw : Honest.total (Honest.restore (p) (d) (n) r.hash prior o).2 ∘
      Honest.readQueries (p) (d) (n) r.hash o.1 = o.2 := by
    funext j
    exact Honest.total_extends _ _ _ (decoded_cells R r prior k tag o j)
  by_cases on : live o.1
  · simp only [visibleWords,observe,inspect,shown,Online.attach,fromTrial,publish,Privacy.view,
      Profile.Prefix.scope,Profile.context,decode,ite_eq_left on]
    exact congrArg some raw
  · simp [visibleWords,observe,inspect,shown,Online.attach,fromTrial,publish,Privacy.view,
      decode,on]

theorem visibleWords_refusal : visibleWords r.hash Refusal = none := rfl

theorem visibleWords_read (x : InputTrace Raw) :
    visibleWords r.hash (observe r (inspect r x)) =
      if releaseBit (observe r (inspect r x)) then some x.2.2.2.2.2.2 else none := by
  rcases x with ⟨R,⟨⟨words,reply⟩,prior⟩,k,log,tag,o⟩
  cases reply with
  | none => rfl
  | some a => rw [visibleWords_signed,releaseBit_signed]

/-- Every returned word is present in the retained cache, including
an actual zero reply. No default from a missing cell is used. -/
theorem visibleWords_cells (x : InputTrace Raw) (j : Fin 3) :
    finalLookup r.hash (observe r (inspect r x)) j =
      if releaseBit (observe r (inspect r x)) then some (x.2.2.2.2.2.2 j) else none := by
  rcases x with ⟨R,⟨⟨words,reply⟩,prior⟩,k,log,tag,o⟩
  cases reply with
  | none => rfl
  | some a =>
    rw [releaseBit_signed]
    by_cases on : live o.1
    · simp only [finalLookup,observe,inspect,shown,Online.attach,fromTrial,publish,Privacy.view,
        Profile.Prefix.scope,Profile.context,decode,ite_eq_left on]
      exact decoded_cells R r prior k tag o j
    · simp [finalLookup,observe,inspect,shown,Online.attach,fromTrial,publish,Privacy.view,
        decode,on]

end DeviceBinding.SharpDate.Bridge

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePmClient
import DeviceBinding.PSDatePmOriginal
import DeviceBinding.FourWalletEndpoint

/-! # A typed regression for one disclosure and overlapping native modules

Reuse the provisioned BLS points, issuer domain and scalar parameters.
This is a new typed wiring exercise. It does not claim that a deployed
schema allows repurposing the DATE attribute as a pseudonym secret. -/

namespace DeviceBinding.DatePm.Example
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def slots : Fin 2 → Fin 6 := ![2,1]
def order : Fin 2 → Fin 2 := ![1,0]

def datePort : DateRangePortConfig 2 :=
  ⟨date.context,0,date.lo,date.hi,date.interval,date.bounds⟩

def pmPort (p : Parameters) : PolynomialPseudonymPortConfig 2 2 :=
  ⟨p.pm.context,order,by decide,p.h2c,p.h2s,p.op,p.z,p.bp₁,
    p.scopeRead,p.zRead,p.bpRead⟩

def policyOK (m : Fin 6 → BLSScalar) := m 1 ≠ 0 ∧ m 2 ≠ 0

theorem seeds (m : Fin 6 → BLSScalar) (h : policyOK m) :
    ∀ j, m (slots (order j)) ≠ 0 := by
  intro j
  fin_cases j
  · exact h.1
  · exact h.2

variable (p : Parameters) (n : Nonce)

noncomputable def bbs : BbsDatePm.Config 6 2 2 BLSScalar where
  setup := (p.base policy.readDisclosed n).issuerSetup p.bp₂
  issuer := (p.signingKey n).publicKey
  width := by decide
  pg := p.ped
  context := []
  indexes := slots
  unique := by decide
  date := datePort
  encode := id
  admits := policyOK
  pm := pmPort p
  uniqueSeeds := by change (List.ofFn order).Nodup; decide
  seedRule := seeds

def ps : PSDatePm.Config 6 2 1 2 BLSScalar where
  pg := p.ped
  base := p.bp₂
  context := []
  pos := slots
  unique := by decide
  rev := fun _ => 0
  distinct := by decide
  disjoint := by
    change [(0 : Fin 6)].Disjoint [2,1]
    simp
  date := datePort
  encode := id
  admits := policyOK
  pm := pmPort p
  uniqueSeeds := by change (List.ofFn order).Nodup; decide
  seedRule := seeds

theorem same : SameConfig (bbs p n) (ps p) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem layout :
    (bbs p n).indexes (bbs p n).date.position = 2 ∧
    (ps p).pos (ps p).date.position = 2 ∧
    (bbs p n).indexes ∘ (bbs p n).pm.positions = ![1,2] ∧
    (ps p).pos ∘ (ps p).pm.positions = ![1,2] ∧
    (ps p).date.position = (ps p).pm.positions 1 ∧
    (ps p).pm.positions 0 ≠ (ps p).date.position := by
  refine ⟨rfl,rfl,?_,?_,rfl,one_ne_zero⟩ <;> funext i <;> fin_cases i <;> rfl

end DeviceBinding.DatePm.Example

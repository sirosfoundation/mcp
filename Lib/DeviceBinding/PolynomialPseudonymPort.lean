-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.ScalarPluginTranscript
import Pseudonym.Protocol

namespace DeviceBinding.AcceptedTranscript

open Socket Star ScalarPluginTranscript

private def pseudonymId : PluginField := ⟨octets "pseudonym/1".toUTF8, by decide⟩

-- A.7.4.3 derives both bases from the exact canonical params by the configured ciphersuite.
def pseudonymScopeDST : Octets :=
  octets "BBS_BLS12381G1_XMD:SHA-256_SSWU_RO_H2G_HM2S_PSEUDONYM_".toUTF8

def pseudonymScalarDST : Octets := pseudonymScopeDST ++ octets "VECT_NYM_SECRETS".toUTF8

/-- The BLS12-381 E1 base point, in canonical compressed form. -/
def pseudonymBasePointOctets : Octets :=
  frameUint 48 0x97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb

/-- The verified setup for the selected pseudonym entry. Original proof outputs can vary
    in the public nym, ordered commitments, envelope digest and verifier nonce. -/
structure PolynomialPseudonymPortConfig (coreCount k : Nat) where
  context : ScalarPluginContext
  positions : Fin k → Fin coreCount
  countBound : k ≤ 64
  hashToCurve : Octets → Octets → Option BlsG1
  hashToScalar : BbsHashToScalar
  scopePoint : BlsG1
  scopeScalar : BLSScalar
  basePoint : BlsG1
  scopePointRead : hashToCurve pseudonymScopeDST context.params.val = some scopePoint
  scopeScalarRead : hashToScalar pseudonymScalarDST context.params.val = some scopeScalar
  basePointRead : readBlsG1 false (bytes pseudonymBasePointOctets) = some basePoint

structure PolynomialPseudonymPortStatement (k : Nat) where
  commitments : Fin k → BlsG1
  nym : BlsG1
  digest : BindingDigest
  nonce : PluginNonce

namespace PolynomialPseudonymPortConfig

variable {coreCount k : Nat} (cfg : PolynomialPseudonymPortConfig coreCount k)

/-- Project the wire in the same coefficient order as A.7.4. -/
def wire : List Nat := List.ofFn (fun j => (cfg.positions j).val)

def native (s : PolynomialPseudonymPortStatement k) : Pseudonym.Statement BLSScalar BlsG1 k :=
  ⟨cfg.scopePoint, cfg.scopeScalar, cfg.basePoint, s.commitments, s.nym⟩

private def challengeFields (s : PolynomialPseudonymPortStatement k) (t : Pseudonym.First BlsG1 k) :
    List (String × PluginField) :=
  commonFields pseudonymId cfg.context s.digest s.nonce ++
    [("D", pointsField cfg.countBound s.commitments), ("nym", pointField s.nym),
      ("T1", pointsField cfg.countBound t.1), ("T2", pointField t.2)]

/-- A.7.4.4's precise `Tr` input, with fixed scope functions and original varying fields. -/
def payload (s : PolynomialPseudonymPortStatement k) (t : Pseudonym.First BlsG1 k) : ByteArray :=
  encode "ETSI-TS-119-476-2/BBS-CD/1/pseudonym/challenge" (cfg.challengeFields s t)

theorem payload_inj {s s' : PolynomialPseudonymPortStatement k} {a a' : Pseudonym.First BlsG1 k}
    (h : cfg.payload s a = cfg.payload s' a') : s = s' ∧ a = a' := by
  have labels : (cfg.challengeFields s a).map Prod.fst = (cfg.challengeFields s' a').map Prod.fst := by
    simp only [challengeFields, commonFields, List.cons_append, List.nil_append, List.map_cons]
  have fields := encode_inj "ETSI-TS-119-476-2/BBS-CD/1/pseudonym/challenge" labels h
  simp only [challengeFields, commonFields, List.cons_append, List.nil_append,
    List.cons.injEq, Prod.mk.injEq, true_and, and_true] at fields
  obtain ⟨digest, nonce, commitments, nym, first, last⟩ := fields
  cases s
  cases s'
  cases digestField_inj digest
  cases nonceField_inj nonce
  cases pointsField_inj cfg.countBound commitments
  cases pointField_inj nym
  exact ⟨rfl, Prod.ext (pointsField_inj cfg.countBound first) (pointField_inj last)⟩

/-- The actual PM equations, with the canonical representative of the field challenge. -/
noncomputable def fs (pg : PedGens BlsG1) : CompactFS (PolynomialPseudonymPortStatement k)
    (Pseudonym.Proof BLSScalar k) (Pseudonym.First BlsG1 k) Nat where
  checks s := (Pseudonym.fs pg).checks (cfg.native s)
  firstMsg s := (Pseudonym.fs pg).firstMsg (cfg.native s)
  chal _ p := p.1.val

theorem accepts (pg : PedGens BlsG1) (s : PolynomialPseudonymPortStatement k)
    (p : Pseudonym.Proof BLSScalar k) (answer : BLSScalar) :
    (cfg.fs pg).accepts s p answer.val = (Pseudonym.fs pg).accepts (cfg.native s) p answer := by
  change (_ && decide (p.1.val = answer.val)) = (_ && decide (p.1 = answer))
  by_cases equality : p.1 = answer
  · simp [equality]
    rfl
  · have hVal : p.1.val ≠ answer.val := fun h => equality (ZMod.val_injective _ h)
    simp [equality, hVal]

/-- The scalar role constructed from a statement and proof read by the caller. -/
noncomputable def verifierPort {Out : Type} (pg : PedGens BlsG1)
    (statement : Out → PolynomialPseudonymPortStatement k) (proof : Out → Pseudonym.Proof BLSScalar k) :
    ScalarVerifierPort Out where
  Stmt := PolynomialPseudonymPortStatement k
  Proof := Pseudonym.Proof BLSScalar k
  Commit := Pseudonym.First BlsG1 k
  fs := cfg.fs pg
  statement := statement
  proof := proof
  payload := cfg.payload
  payload_inj _ _ _ _ := cfg.payload_inj

/-- The PM socket meaning is the existing polynomial-opening meaning. -/
def meaning : Meaning BLSScalar BlsG1 (PolynomialPseudonymPortStatement k) where
  commits s := (Pseudonym.meaning (F := BLSScalar)).commits (cfg.native s)
  iss s := (Pseudonym.meaning (F := BLSScalar)).iss (cfg.native s)
  Wit := Pseudonym.Openings BLSScalar k
  rel s := (Pseudonym.meaning (F := BLSScalar)).rel (cfg.native s)
  Brk := Empty
  breaks _ b := b.elim

/-- On the witness branch, the ordered commitment openings determine the returned nym
    through the registered polynomial evaluation. -/
theorem polynomial_relation (s : PolynomialPseudonymPortStatement k) (ops : List (BLSScalar × BLSScalar))
    (w : Pseudonym.Openings BLSScalar k) :
    cfg.meaning.rel s ops w ↔ ops = List.ofFn w ∧
      Pseudonym.polynomialValue cfg.scopeScalar (fun i => (w i).1) • cfg.scopePoint = s.nym := Iff.rfl

/-- The field extractor implemented by the public pseudonym proof. -/
def extract (s : PolynomialPseudonymPortStatement k) (p q : Pseudonym.Proof BLSScalar k) : cfg.meaning.Result :=
  Pseudonym.extractor (cfg.native s) p q

theorem sound (pg : PedGens BlsG1) {s : PolynomialPseudonymPortStatement k}
    {p q : Pseudonym.Proof BLSScalar k} (h : (cfg.fs pg).TranscriptPair s p q) :
    cfg.meaning.Holds pg s (cfg.extract s p q) := by
  have different : p.1 ≠ q.1 := fun same => h.2.2.2 (congrArg ZMod.val same)
  have pair : (Pseudonym.fs pg).TranscriptPair (cfg.native s) p q := ⟨h.1, h.2.1, h.2.2.1, different⟩
  refine Pseudonym.pairSound pg (cfg.native s) p q ⟨pair, ?_⟩
  exact decide_eq_true different

noncomputable def pluginPort {Out : Type} (pg : PedGens BlsG1)
    (statement : Out → PolynomialPseudonymPortStatement k) (proof : Out → Pseudonym.Proof BLSScalar k) :
    ScalarPluginPort (cfg.verifierPort pg statement proof) pg where
  meaning := cfg.meaning
  extract := cfg.extract
  sound := fun _ _ _ => cfg.sound pg
  wire := fun _ => cfg.wire

/-- The PM view uses the exact ordered projection from the BBS commitment list. -/
theorem wired (s : PolynomialPseudonymPortStatement k) (core : Fin coreCount → BlsG1)
    (h : s.commitments = core ∘ cfg.positions) :
    (∀ i ∈ cfg.wire, i < (List.ofFn core).length) ∧
      cfg.meaning.commits s = cfg.wire.map (fun i => (List.ofFn core).getD i 0) := by
  change _ ∧ List.ofFn s.commitments = _
  rw [h]
  exact wireOfPositions cfg.positions core

end PolynomialPseudonymPortConfig

end DeviceBinding.AcceptedTranscript

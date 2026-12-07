-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2FourHolder
import DeviceBinding.G2HolderReadback

/-! # The honest scalar entries survive every subsequent lookup in the four-entry run -/

namespace DeviceBinding.AcceptedTranscript.G2

open BbsVectorPrivacy CanonicalFourSlot OracleComp OracleSpec Socket
open Star

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}
variable [AddCommGroup Tom] [Module TomScalar Tom]
variable (h : FourEntryHolderConfig L N U k Tom cfg)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)

structure HolderScalarEvidence (finish : h.Cache) (b : BbsStageOutput L N)
    (d : Agm.Range.Proof BLSScalar BlsG1) (p : Pseudonym.Proof BLSScalar k) : Prop where
  fields : ∃ a : Announcements BlsG1 N, b.1 = h.issued.fields h.request a
  dateSize : d.digits.length = h.dateCfg.digitCount
  bbs : ∃ answer, finish (scalarKey 0 (bbsPortPayload h.request b.1 (bbsPortFirstMsg h.request b.1 b.2))) = some answer ∧
    (bbsPortFs h.request pd).accepts b.1 b.2 (bbsScalarView answer.1) = true
  date : ∃ answer, finish (scalarKey 1 (h.dateCfg.payload h.dateStatement
    ((h.dateCfg.fs h.request.pedersen).firstMsg h.dateStatement d))) = some answer ∧
    (h.dateCfg.fs h.request.pedersen).accepts h.dateStatement d (bbsScalarView answer.1) = true
  pm : ∃ answer, finish (scalarKey 2 (h.pseudonymCfg.payload h.pseudonymStatement
    ((h.pseudonymCfg.fs h.request.pedersen).firstMsg h.pseudonymStatement p))) = some answer ∧
    (h.pseudonymCfg.fs h.request.pedersen).accepts h.pseudonymStatement p (bbsScalarView answer.1) = true

/-- All three proof responses came from this execution of the wallet, and can be read in
the cache returned after the device prover. No independence of adjacent stage caches is required. -/
theorem fourEntryHolder_scalarEvidence
    (bp : pd.bp2 = h.bbsStatement.bp₂) (pk : pd.W = h.bbsStatement.pk)
    (x : BLSScalar) (admitted : h.Admitted x) (start finish : h.Cache)
    (b : BbsStageOutput L N) (d : Agm.Range.Proof BLSScalar BlsG1)
    (p : Pseudonym.Proof BLSScalar k) (v : h.DeviceView)
    (returned : (some (b,d,p,v),finish) ∈ support ((fourEntryHolder h).run start)) :
    HolderScalarEvidence h pd finish b d p := by
  obtain ⟨c₁,c₂,c₃,hb,hd,hp,he⟩ := fourEntryHolder_some h start finish b d p v returned
  obtain ⟨ab,lb,vb⟩ := h.bbsStage_some pd bp pk x admitted.related start c₁ b hb
  have dw := dateWitness_related h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic
    h.dateOpening (h.issued.core.opens _ _) admitted.dateLower admitted.dateUpper
  obtain ⟨⟨ad,ld,vd⟩,keepD⟩ := dateFromTape_support h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic
    h.dateOpening h.dateTape dw c₁ (z := (d,c₂)) hd
  have size : d.digits.length = h.dateCfg.digitCount := by
    simp only [FourEntryHolderConfig.dateStage, dateFromTape, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hd
    obtain ⟨a, _, eq⟩ := hd
    cases eq
    simpa only [dateProof, List.length_ofFn] using (dateDigitCount h.dateCfg).symm
  simp only [FourEntryHolderConfig.pseudonymStage, pseudonymFromSampler, StateT.run_bind, StateT.run_lift,
    bind_assoc, pure_bind, mem_support_bind_iff] at hp
  obtain ⟨mask, _, hm⟩ := hp
  obtain ⟨vp,keepP⟩ := pseudonymFromMask_support h.pseudonymCfg h.request.pedersen h.pseudonymStatement
    h.pseudonymOpenings mask admitted.pseudonym c₂ (z := (some p,c₃)) hm
  obtain ⟨ap,lp,vp⟩ := vp p rfl
  obtain ⟨out,hout,_,rfl,_⟩ := h.deviceStage_some c₃ finish v he
  have keepE (i : Fin 3) (payload : ByteArray) : out.cache (scalarKey i payload) = c₃ (scalarKey i payload) := by
    unfold scalarKey
    split <;> apply SharedBitWirePrivacy.realMixed_preserves_scalar h.deviceCodec h.deviceContext h.deviceWitness c₃ hout
  exact ⟨h.bbsStage_fields start c₁ b hb, size,
    ⟨ab, (keepE _ _).trans (keepP _ _ (keepD _ _ lb)), vb⟩,
    ⟨ad, (keepE _ _).trans (keepP _ _ ld), vd⟩, ⟨ap,(keepE _ _).trans lp,vp⟩⟩

end DeviceBinding.AcceptedTranscript.G2

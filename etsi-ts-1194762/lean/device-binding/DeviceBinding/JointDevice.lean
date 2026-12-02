-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SocketAdapter
import Socket.Proofs.Joint

/-! # Conditional joint extraction with the BBS core

The core's accepted CD-10 pair has returned the signature case of `coreHolds`.
Its ordered openings are selected at the same wired positions as the device
entry's commitments. When the signed limbs satisfy the device issuance
predicate, the device pair yields a signature for the original device message
and exactly those limbs, or an explicit BLS or Tom-256 binding failure.

The ACL2 presentation/issuance books certify ordered view selection and the
non-batched verifier's checks. This theorem uses their typed data interface.
The byte-to-typed correspondence for a mixed setting must account for hash
collisions and apply the parser and encoding facts for each slot.
-/

namespace DeviceBinding

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]
  {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {pg : Socket.PedGens G1} {GT HT : Tom} {cfg : TransferConfig} {stmt : PublicStatement G1} {profile : Profile}
  {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}
  {c c' : BindingDigest × ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
  {a b : DeviceResponses stmt.commitments.length cfg.reps}

/-- A compatible, non-batched device pair composed with CD-10's signature case and EV-3 wiring. -/
theorem parsedDevice_jointResult
    (ha : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c.2 a)
    (hb : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c'.2 b)
    (compat : (deviceDerivedSlot profile stmt.commitments.length cfg.reps cfg.bc).toPair.compat c c' = true)
    {L : Nat} {CoreStmt : Type} {coreStmt : CoreStmt} {sg : Socket.SigGens G1 L} {issuer : BLSScalar}
    {dom : CoreStmt → BLSScalar} {coreD : CoreStmt → List G1} {cidx : CoreStmt → List (Fin L)}
    {disclosed : CoreStmt → List (Fin L × BLSScalar)}
    {coreOpenings : List (BLSScalar × BLSScalar)} {messages : Fin L → BLSScalar}
    {sigPoint : G1} {sigScalar : BLSScalar}
    (hCD10 : Socket.coreHolds sg pg issuer dom coreD cidx disclosed coreStmt
      (.sig coreOpenings messages sigPoint sigScalar))
    (wire : List Nat) (wireInRange : ∀ i ∈ wire, i < (coreD coreStmt).length)
    (hWire : stmt.commitments = wire.map fun i => (coreD coreStmt).getD i 0)
    (hIssued : IsDeviceEncoding stmt.limbBits
      (wire.map fun i => (((cidx coreStmt).map messages).getD i 0).val)) :
    let signed := wire.map fun i => ((cidx coreStmt).map messages).getD i 0
    let wired := wire.map fun i => coreOpenings.getD i (0, 0)
    (∃ sig, wired.map Prod.fst = signed ∧ ParsedDeviceSignature order messageHash stmt wired sig) ∨
      (∃ (D : G1) (op coreOp : BLSScalar × BLSScalar), Socket.Opens pg D op ∧ Socket.Opens pg D coreOp ∧
        Socket.PedRel pg op coreOp) ∨ ∃ collision, ValidTomCollision GT HT collision := by
  let meaning := parsedSocketMeaning (G1 := G1) order messageHash GT HT
  let signed := wire.map fun i => ((cidx coreStmt).map messages).getD i 0
  let wired := wire.map fun i => coreOpenings.getD i (0, 0)
  have hSigned : wired.map Prod.fst = signed := by
    simp only [wired, signed, List.map_map]
    apply List.map_congr_left
    intro i _
    have h := List.getD_map (l := coreOpenings) (d := ((0, 0) : BLSScalar × BLSScalar)) (n := i) Prod.fst
    rw [hCD10.2.1] at h
    exact h.symm
  have hOpenWire : List.Forall₂ (Socket.Opens pg) stmt.commitments wired := by
    rw [hWire]
    exact Socket.forall₂_wire hCD10.1 wireInRange
  obtain ⟨result, holds⟩ := parsedDevice_socketResult ha hb compat
  cases result with
  | inr col => exact Or.inr (Or.inr ⟨col, holds⟩)
  | inl result =>
    obtain ⟨ops, sig⟩ := result
    obtain ⟨hOps, hSig⟩ := holds
    by_cases hMismatch : ∃ op coreOp, (op, coreOp) ∈ ops.zip wired ∧ op ≠ coreOp
    · obtain ⟨op, coreOp, pair, hne⟩ := hMismatch
      obtain ⟨D, hDop, hDcore⟩ := Socket.zip_opens_same hOps hOpenWire op coreOp pair
      exact Or.inr (Or.inl ⟨D, op, coreOp, hDop, hDcore, Socket.pedRel_of_opens hDop hDcore hne⟩)
    · have hEq : ops = wired := by
        apply Socket.eq_of_zip_eq (hOps.length_eq.symm.trans hOpenWire.length_eq)
        intro op coreOp pair
        by_contra hne
        exact hMismatch ⟨op, coreOp, pair, hne⟩
      have hIss : meaning.iss stmt (ops.map Prod.fst) := by
        rw [hEq, hSigned]
        simpa only [meaning, parsedSocketMeaning, deviceMeaning, signed, List.map_map, Function.comp_def] using hIssued
      have hWitness : ParsedDeviceSignature order messageHash stmt ops sig := hSig hIss
      rw [hEq] at hWitness
      exact Or.inl ⟨sig, hSigned, hWitness⟩

end DeviceBinding

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerFixedWorld
import DeviceBinding.AnonymousRegisteredIssuerKeyTrace

namespace DeviceBinding.AnonymousEnrollment.RegisteredIssuer
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {honest controlled L width limbs : Nat} {G1 State : Type}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The issuer key can be sampled before the public registration read, including
on aborts: the abort output does not reveal the unused key. -/
theorem publicPrefixKeyed_fixed_reorder (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (publicPrefixKeyed I schema choose pre pub) =ᵈ
      (do let k ← I.keyGen
          let controlledKeys ← fixedPublic sha shake (choose pub)
          match register pub controlledKeys with
          | none => pure none
          | some registry => do
            let (state,issued) ← fixedPublic sha shake
              ((simulateQ (issueStep I k registry schema)
                (pre (I.pk k) registry.publicKey)).run [])
            pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩))) := by
  let keys := fixedPublic sha shake (choose pub)
  let tail := fun controlledKeys k =>
    match register pub controlledKeys with
    | none => (pure none : ProbComp (Option (I.K × PublicPrefix schema I.PK G1 State honest controlled)))
    | some registry => do
      let (state,issued) ← fixedPublic sha shake
        ((simulateQ (issueStep I k registry schema)
          (pre (I.pk k) registry.publicKey)).run [])
      pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩))
  have hprefix : fixedPublic sha shake (publicPrefixKeyed I schema choose pre pub) =
      (keys >>= fun controlledKeys =>
        match register pub controlledKeys with
        | none => pure none
        | some registry => I.keyGen >>= fun k =>
            fixedPublic sha shake ((simulateQ (issueStep I k registry schema)
              (pre (I.pk k) registry.publicKey)).run []) >>= fun (state,issued) =>
              pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩))) := by
    unfold publicPrefixKeyed
    rw [fixedPublic_bind]
    apply bind_congr
    intro controlledKeys
    cases h : register pub controlledKeys with
    | none => simp [fixedPublic, fixedMixedShake]
    | some registry =>
      simp only [fixedPublic_bind, fixedPublic_coins]
      apply bind_congr
      intro k
      simp [fixedPublic, fixedMixedShake]
  rw [hprefix]
  have addKey : (keys >>= fun controlledKeys =>
      match register pub controlledKeys with
      | none => pure none
      | some registry => I.keyGen >>= fun k =>
          fixedPublic sha shake ((simulateQ (issueStep I k registry schema)
            (pre (I.pk k) registry.publicKey)).run []) >>= fun (state,issued) =>
            pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩))) =ᵈ
      (keys >>= fun controlledKeys => I.keyGen >>= fun k => tail controlledKeys k) := by
    apply _root_.EvalDistEq.bind_right
    intro controlledKeys
    cases h : register pub controlledKeys with
    | none =>
      simpa only [tail, h] using
        (OracleComp.EvalDistEq.bind_const I.keyGen
          (pure none : ProbComp (Option (I.K × PublicPrefix schema I.PK G1 State honest controlled)))).symm
    | some registry =>
      simp only [tail, h, bind_assoc]
      exact EvalDistEq.rfl
  exact addKey.trans (by simpa only [tail, keys] using
    (OracleComp.EvalDistEq.bind_bind_swap keys I.keyGen tail))


/-- The selected issuer key, public prefix, and complete successful BBS
signing history, with aborts yielding an empty history. -/
def keyedIssueSummary (schema : Schema L width limbs)
    (out : Option (I.K × PublicPrefix schema I.PK G1 State honest controlled)) :
    Option (I.K × PublicPrefix schema I.PK G1 State honest controlled) ×
      List (Fin L → BLSScalar) :=
  (out, match out with
    | none => []
    | some (_,ctx) => successfulVectors ctx.registry schema ctx.issued)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Sampling the issuer key outside the registered prefix yields the exact
BBS challenger transcript, not merely an upper bound on a selected event. -/
theorem publicPrefixKeyed_challenger_joint (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    keyedIssueSummary I schema <$>
        fixedPublic sha shake (publicPrefixKeyed I schema choose pre pub) =ᵈ
      (do let k ← I.keyGen
          let z ← (simulateQ (signImpl I k)
            (publicPrefixForward I schema choose pre pub (I.pk k) sha shake)).run []
          pure (z.1.map (fun ctx => (k,ctx)),z.2)) := by
  have swap := (publicPrefixKeyed_fixed_reorder I schema choose pre pub sha shake).map
    (keyedIssueSummary I schema)
  simp only [map_bind] at swap
  apply swap.trans
  apply _root_.EvalDistEq.bind_right
  intro k
  have joint := publicPrefixForward_joint I schema choose pre pub k sha shake
  rw [joint]
  simp only [map_bind, bind_assoc]
  apply _root_.EvalDistEq.bind_right
  intro controlledKeys
  cases h : register pub controlledKeys with
  | none => simp [h, keyedIssueSummary]
  | some registry =>
    simp only [h, map_bind, bind_map_left]
    simp only [bind_assoc, pure_bind]
    apply _root_.EvalDistEq.bind_right
    rintro ⟨state, issued⟩
    simp [keyedIssueSummary, successfulVectors]

end DeviceBinding.AnonymousEnrollment.RegisteredIssuer

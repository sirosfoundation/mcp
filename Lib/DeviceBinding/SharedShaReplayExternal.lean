-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayFixed
import DeviceBinding.SharedShaAuthenticationBudget

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

abbrev PublicPhysical := Physical + InnerDigestNative.DigestPort

private def rawPhysical : QueryImpl Raw (OracleComp PublicPhysical)
  | .inl n => PublicPhysical.query (.inl (.inl n))
  | .inr key => PublicPhysical.query (.inr key)

private def externalImpl (shake : ByteArray → Prefix128) : QueryImpl Client (OracleComp PublicPhysical)
  | .inl t => PublicPhysical.query (.inl t)
  | .inr (.inl (.inl key)) => PublicPhysical.query (.inr key)
  | .inr (.inl (.inr (dst, msg))) => bbsScalarView <$> simulateQ rawPhysical (nativeExpand msg dst)
  | .inr (.inr key) => pure (shake key)

/-- Leave the exact physical message queries open for the ECDSA challenger.
Only scalar XMD and the supplied separate SHAKE function are compiled here;
all raw SHA addresses remain publicly queryable during every callback. -/
def lowerExternal {Out : Type} (shake : ByteArray → Prefix128) (P : OracleComp Client Out) :
    OracleComp PublicPhysical Out := simulateQ (externalImpl shake) P

def publicPhysicalSignCost : PublicPhysical.Domain → Bool
  | .inl (.inr _) => true
  | _ => false

def publicShaRequest : PublicPhysical.Domain → Prop
  | .inr _ => True
  | .inl _ => False

instance : DecidablePred publicShaRequest := fun t => by cases t <;> unfold publicShaRequest <;> infer_instance

private theorem external_sha_step (shake : ByteArray → Prefix128) (t : Client.Domain) :
    IsQueryBoundP (externalImpl shake t) publicShaRequest (clientShaCharge t) := by
  have hkey (key : ByteArray) :
      IsQueryBoundP (PublicPhysical.query (.inr key) : OracleComp PublicPhysical BindingDigest) publicShaRequest 1 :=
    (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  rcases t with (n | msg) | ((key | ⟨dst, text⟩) | key)
  · exact (isQueryBoundP_query_iff _ _ _).2 (fun h => h.elim)
  · exact (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)
  · exact hkey key
  · simp only [externalImpl, nativeExpand, expand, raw, simulateQ_map, simulateQ_bind, simulateQ_spec_query,
      simulateQ_pure, rawPhysical, clientShaCharge, isQueryBoundP_map_iff]
    exact isQueryBoundP_bind (m := 2) (hkey _) fun b0 _ =>
      isQueryBoundP_bind (m := 1) (hkey _) fun b1 _ =>
        isQueryBoundP_bind (m := 0) (hkey _) fun _ _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- The native weighted SHA budget also bounds the open public calls. The
physical digest spent inside a forwarded signing request lives with the
challenger, so charging that request is conservative on the public port. -/
theorem lowerExternal_shaBudget {A : Type} (shake : ByteArray → Prefix128) (P : OracleComp Client A) (q : Nat)
    (h : PFunctor.FreeM.IsChargeBound P clientShaCharge q) :
    IsQueryBoundP (lowerExternal shake P) publicShaRequest q := by
  let impl := (externalImpl shake).liftTarget (StateT Unit (OracleComp PublicPhysical))
  have hrun : IsQueryBoundP ((simulateQ impl P).run ()) publicShaRequest q := by
    rw [isQueryBoundP_iff_isChargeBound]
    apply h.run_liftM impl _ ()
    intro t st
    change PFunctor.FreeM.IsChargeBound ((StateT.lift (externalImpl shake t) :
      StateT Unit (OracleComp PublicPhysical) _).run st) _ _
    rw [← isQueryBoundP_iff_isChargeBound, StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) (external_sha_step shake t) (fun _ _ => isQueryBoundP_pure _ _ _)
  have he : (simulateQ impl P).run () = (fun a => (a, ())) <$> lowerExternal shake P := by
    rw [show simulateQ impl P = liftM (simulateQ (externalImpl shake) P) from
      simulateQ_liftTarget (externalImpl shake) P]
    change (StateT.lift (lowerExternal shake P) : StateT Unit (OracleComp PublicPhysical) _).run () = _
    rw [StateT.run_lift]
    exact (map_eq_bind_pure_comp _ _ _).symm
  rwa [he, isQueryBoundP_map_iff] at hrun

private theorem rawPhysical_signFree {A : Type} (P : OracleComp Raw A) :
    IsQueryBoundP (simulateQ rawPhysical P) (fun t => publicPhysicalSignCost t = true) 0 := by
  apply isQueryBoundP_simulateQ_zero
  intro t
  cases t <;> exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)

/-- Opening the signer leaves the physical count unchanged. In particular,
expanding a scalar request into public SHA cannot add signing requests. -/
theorem lowerExternal_signBudget {A : Type} (shake : ByteArray → Prefix128) (P : OracleComp Client A) (q : Nat)
    (h : IsQueryBoundP P (fun t => physicalSignCost t = true) q) :
    IsQueryBoundP (lowerExternal shake P) (fun t => publicPhysicalSignCost t = true) q := by
  refine h.simulateQ_of_step (impl := externalImpl shake) ?_ ?_
  · intro t ht
    rcases t with (n | msg) | ((key | ⟨dst, text⟩) | key) <;> simp [physicalSignCost] at ht
    exact (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)
  · intro t ht
    rcases t with (n | msg) | ((key | ⟨dst, text⟩) | key)
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
    · exact (ht rfl).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
    · rw [externalImpl, isQueryBoundP_map_iff]
      exact rawPhysical_signFree _
    · exact isQueryBoundP_pure _ _ _

private theorem externalStep_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (t : Client.Domain) :
    simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) shaFn) (externalImpl shake t) =
      fixedClientImpl shaFn shake t := by
  rcases t with t | ((key | ⟨dst, msg⟩) | key) <;>
    simp [externalImpl, Signing.ReplayAuxiliary.resolve, fixedClientImpl, nativeExpand, expand, rawPhysical, raw, fixedExpand]

/-- Resolving its single raw SHA port recovers the open physical game with
recomputed scalar XMD. Physical signing requests are preserved verbatim. -/
theorem lowerExternal_fixed {Out : Type} (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) :
    simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) shaFn) (lowerExternal shake P) =
      fixedClient shaFn shake P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [lowerExternal, fixedClient, simulateQ_bind, simulateQ_spec_query, externalStep_fixed] at ih ⊢
    exact bind_congr ih

def publicShaDisagreement (left right : ByteArray → BindingDigest) : PublicPhysical.Domain → Bool
  | .inl _ => false
  | .inr key => decide (left key ≠ right key)

/-- Two virtual SHA completions give exactly the same physical prefix if
the prefix cannot query a differing byte key. This compares the actual raw
reads after XMD expansion, including adaptive block addresses. -/
theorem resolvePublic_agrees {A : Type} (left right : ByteArray → BindingDigest)
    (P : OracleComp PublicPhysical A)
    (h : IsQueryBoundP P (fun t => publicShaDisagreement left right t = true) 0) :
    simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) left) P =
      simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) right) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp only [simulateQ_pure]
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query]
    have hstep : Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) left t =
        Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) right t := by
      cases t with
      | inl _ => rfl
      | inr key =>
        have he : left key = right key := by
          by_contra hn
          exact (Nat.not_lt_zero 0) (h.1.resolve_left (by simp [publicShaDisagreement, hn]))
        simp only [Signing.ReplayAuxiliary.resolve, he]
    rw [hstep]
    refine bind_congr fun z => ih z ?_
    simpa [Nat.zero_sub] using h.2 z

/-- The public-key-only late adversary. Its usual chronological signing
challenger can be supplied externally, while the callback coordinator sees
the public raw SHA oracle selected for that invocation. -/
def externalLateAdversary (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (Q : P256Point) : OracleComp PublicPhysical (ByteArray × Signing.Signature P256Scalar) := do
  let (target, st) ← lowerExternal shake (client.original Q)
  let signature ← lowerExternal shake (client.replays Q st)
  pure (Signing.lateSignatureOutput fallback target signature)

theorem externalLateAdversary_signBudget (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (Q : P256Point) (qOriginal qReplay : Nat)
    (hOriginal : IsQueryBoundP (client.original Q) (fun t => physicalSignCost t = true) qOriginal)
    (hReplay : ∀ st, IsQueryBoundP (client.replays Q st) (fun t => physicalSignCost t = true) qReplay) :
    IsQueryBoundP (externalLateAdversary shake client fallback Q)
      (fun t => publicPhysicalSignCost t = true) (qOriginal + qReplay) := by
  unfold externalLateAdversary
  refine isQueryBoundP_bind (lowerExternal_signBudget shake _ qOriginal hOriginal) (fun z _ => ?_)
  exact isQueryBoundP_bind (m := 0) (lowerExternal_signBudget shake _ qReplay (hReplay z.2))
    (fun _ _ => isQueryBoundP_pure _ _ _)

theorem externalLateAdversary_shaBudget (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (Q : P256Point) (qOriginal qReplay : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound (client.original Q) clientShaCharge qOriginal)
    (hReplay : ∀ st, PFunctor.FreeM.IsChargeBound (client.replays Q st) clientShaCharge qReplay) :
    IsQueryBoundP (externalLateAdversary shake client fallback Q) publicShaRequest (qOriginal + qReplay) := by
  unfold externalLateAdversary
  refine isQueryBoundP_bind (lowerExternal_shaBudget shake _ qOriginal hOriginal) (fun z _ => ?_)
  exact isQueryBoundP_bind (m := 0) (lowerExternal_shaBudget shake _ qReplay (hReplay z.2))
    (fun _ _ => isQueryBoundP_pure _ _ _)

theorem externalLateAdversary_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (Q : P256Point) :
    simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) shaFn)
      (externalLateAdversary shake client fallback Q) =
      Signing.lateForgeryReduction (client.fixed shaFn shake) fallback Q := by
  simp only [externalLateAdversary, Signing.lateForgeryReduction, ReplayClient.fixed,
    simulateQ_bind, simulateQ_pure, lowerExternal_fixed]

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Resolve a virtual public table while sending physical signing to an
immutable hash, under exact agreement on every reachable signing message. -/
theorem lowerExternal_immutableSigner {A : Type} (secret : P256Scalar)
    (virtual physical : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog)
    (h : IsQueryBoundP (fixedClient virtual shake P)
      (fun t => signingDisagreement virtual physical t = true) 0) :
    simulateQ (Signing.Table.fixed virtual) (lowerRaw (compileMarked secret shake P log)) =
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ physical) secret)
          (simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) virtual)
            (lowerExternal shake P))).run log := by
  rw [lowerExternal_fixed]
  exact compileFixed_immutableSigner secret virtual physical shake P log h

end DeviceBinding.SharedShaReplay

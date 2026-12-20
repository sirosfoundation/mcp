-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkRegisteredPass

/-! # The original pass of the SHAKE replay experiment

On the first pass every coin is fresh and every signing request is actually
forwarded. Accounting for the original verifier score therefore does not
require coupling two different signers.
-/

namespace DeviceBinding.Signing.ReplayAuxiliary
open OracleComp OracleSpec Rewinding

variable {E K V Out : Type} {Aux : OracleSpec E}

private theorem freshTape (P : OracleComp (Table.Spec K V + Aux) Out)
    (w : FixedTape.tapeSpec.QueryCache) (cursor : FixedTape.Cursor) (fresh : FixedTape.Fresh w cursor) :
    (simulateQ (relay fixedTapePassImpl) P).run' (w, cursor) = P := by
  induction P using OracleComp.inductionOn generalizing w cursor with
  | pure _ => simp
  | query_bind t next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
    rcases t with (n | key) | t
    · change embed (liftComp ((FixedTape.answer n).run (w, cursor)) (Table.Spec K V)) >>= _ = _
      rw [FixedTape.answer_run, randomOracle.run_eq, fresh n (cursor n) le_rfl]
      simp only [embed, liftComp_bind, liftComp_pure, map_bind, map_pure, simulateQ_bind, simulateQ_pure]
      refine (bind_assoc (m := OracleComp (Table.Spec K V + Aux)) _ _ _).trans ?_
      exact bind_congr fun u => ih u _ _ (fresh_cacheQuery fresh n u)
    · change embed ((StateT.lift ((Table.Spec K V).query (.inr key)) :
        StateT (fixedTape.World × fixedTape.Cursor) (OracleComp (Table.Spec K V)) V).run (w, cursor)) >>= _ = _
      rw [StateT.run_lift]
      simp only [embed, simulateQ_bind, simulateQ_pure, simulateQ_spec_query, bind_assoc, pure_bind]
      exact bind_congr fun v => ih v _ _ fresh
    · rw [relay_aux]
      simp only [bind_map_left]
      exact bind_congr fun v => ih v _ _ fresh

/-- Drop a new private tape while retaining the caller output, addressed
reply cache, and all open signing and primitive-oracle operations. -/
theorem firstTapePass {F Msg : Type} [DecidableEq Msg]
    (P : OracleComp (Table.ReplySpec F Msg + Aux) Out) (cache : SigningCache F Msg) :
    (fun z => (z.1, z.2.2)) <$> forwardTapePass P (fixedTape.empty, cache) =
      (simulateQ (relay Table.forward) P).run cache := by
  have fresh := freshTape P fixedTape.empty fixedTape.begin (fun _ _ _ => rfl)
  rw [StateT.run'_eq] at fresh
  unfold forwardTapePass
  simp only [Functor.map_map, simulateQ_map, StateT.run_map]
  conv_rhs => rw [← fresh]
  simp only [simulateQ_map, StateT.run_map]

end DeviceBinding.Signing.ReplayAuxiliary

namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec Signing.ReplayAuxiliary

/-- Direct pass logging leaves all oracle calls open, including signing
requests on messages already submitted earlier in the pass. -/
def logPass : QueryImpl Client (StateT (Signing.PassLog P256Scalar ByteArray) (OracleComp Client))
  | .inl (.inr msg) => fun st => (fun sig => (sig, Signing.advanceLog st msg sig)) <$> sign msg
  | t => StateT.lift (Client.query t)

private theorem forwardOriginal {A : Type} (P : OracleComp Client A)
    (st : Signing.PassLog P256Scalar ByteArray) (cache : Signing.SigningCache P256Scalar ByteArray)
    (fresh : Signing.EmptyAfter cache st.1) :
    (simulateQ (relay Signing.Table.forward) ((simulateQ (relay addressPhysical) P).run st)).run' cache =
      (simulateQ logPass P).run st := by
  induction P using OracleComp.inductionOn generalizing st cache with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run'_bind']
    rcases t with (n | msg) | aux
    · have step : (simulateQ (relay (Aux := ReplayAux) Signing.Table.forward)
          ((relay (Aux := ReplayAux) addressPhysical (.inl (.inl n))).run st)).run cache =
          (fun v => ((v, st), cache)) <$> (Client.query (.inl (.inl n)) : OracleComp Client _) := by
        change (simulateQ (relay (Aux := ReplayAux) Signing.Table.forward) ((fun v => (v, st)) <$> ((Addressed + ReplayAux).query (.inl (.inl n)) :
          OracleComp (Addressed + ReplayAux) _))).run cache = _
        rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
        rfl
      rw [step]
      change _ = (StateT.lift (Client.query (.inl (.inl n))) :
        StateT (Signing.PassLog P256Scalar ByteArray) (OracleComp Client) _).run st >>= _
      rw [StateT.run_lift]
      simp only [bind_map_left, bind_assoc, pure_bind]
      exact bind_congr fun v => ih v st cache fresh
    · have miss := fresh st.1 msg le_rfl
      have step : (simulateQ (relay (Aux := ReplayAux) Signing.Table.forward)
          ((relay (Aux := ReplayAux) addressPhysical (.inl (.inr msg))).run st)).run cache =
          (fun v => ((v, Signing.advanceLog st msg v), Function.update cache (st.1,msg) (some v))) <$> sign msg := by
        change (simulateQ (relay (Aux := ReplayAux) Signing.Table.forward) (embed (Aux := ReplayAux)
          ((fun v => (v, Signing.advanceLog st msg v)) <$> (Addressed.query (.inr (st.1,msg)) : OracleComp Addressed _)))).run cache = _
        simp only [embed, simulateQ_map, simulateQ_spec_query, StateT.run_map]
        change _ <$> (embed (Aux := ReplayAux) ((Signing.Table.forward (.inr (st.1,msg))).run cache)) = _
        simp [Signing.Table.forward, StateT.run, miss, embed, sign, Functor.map_map]
      rw [step]
      change _ = ((fun v => (v, Signing.advanceLog st msg v)) <$> sign msg) >>= _
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      apply bind_congr
      intro v
      apply ih
      intro i m hi
      have ne : (i,m) ≠ (st.1,msg) := by
        intro same
        have eq := congrArg Prod.fst same
        change st.1 + 1 ≤ i at hi
        change i = st.1 at eq
        omega
      rw [Function.update_of_ne ne]
      exact fresh i m (Nat.le_trans (Nat.le_succ _) hi)
    · simp only [relay_aux, simulateQ_map, simulateQ_spec_query, StateT.run_map, logPass,
        StateT.run_lift, bind_map_left]
      exact bind_congr fun v => ih v st cache fresh

/-- The first memoized pass returns exactly the ordinary observed output
and signing log as an open oracle program. In particular this holds before
choosing the SHA-256 table or interpreting the physical signer. -/
theorem tapePass_original {A : Type} (P : OracleComp Client A) :
    Prod.fst <$> tapePass P (Rewinding.fixedTape.empty, fun _ => none) =
      (fun z => (z.1, z.2.2)) <$> (simulateQ logPass P).run (0, []) := by
  unfold tapePass
  let body := (simulateQ (relay addressPhysical) P).run (0, [])
  let tracked := (fun z : A × Signing.PassLog P256Scalar ByteArray => (z.1,z.2.2)) <$> body
  have tape := firstTapePass (Aux := ReplayAux) tracked (fun _ => none)
  have project := congrArg (fun prog => Prod.fst <$> prog) tape
  simp only [Functor.map_map] at project
  refine project.trans ?_
  have forward := forwardOriginal P (0, []) (fun _ => none) (fun _ _ _ => rfl)
  rw [StateT.run'_eq] at forward
  have logged := congrArg (fun prog => (fun z : A × Signing.PassLog P256Scalar ByteArray => (z.1,z.2.2)) <$> prog) forward
  simpa only [tracked, body, simulateQ_map, StateT.run_map, Functor.map_map] using logged

open Socket CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The target fixed before the replay has exactly the law of the ordinary
registered verifier's target. It uses the original nonce point, message,
and successful signing log for its acceptance and freshness checks. -/
theorem registeredOneReplay_originalTarget (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (parsed : ParsedBindingTail pg v)
    (prover : P256Point → OracleComp Client Out) (Q : P256Point) :
    let client := registeredOneReplay (profile := profile) pg v GT HT valid k schemaWidth nonce parsed prover
    let pass := observePublicPass (profile := profile) pg v parsed (prover Q)
    Prod.fst <$> client.original Q =
      (fun z => if registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (z.1, z.2.2)
          then some (signingTarget v.device z.1.output) else none) <$>
        (simulateQ logPass pass).run (0, []) := by
  let pass := observePublicPass (profile := profile) pg v parsed (prover Q)
  let score := fun z : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog =>
    if registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce z
      then some (signingTarget v.device z.1.output) else none
  have original := congrArg (fun prog => score <$> prog) (tapePass_original pass)
  simp only [Functor.map_map] at original
  refine Eq.trans ?_ original
  simp only [registeredOneReplay, Signing.initSigningTape, embed, simulateQ_pure, pure_bind, map_bind]
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨⟨obs, log⟩, memo⟩
  dsimp only [score, Function.comp_apply]
  split <;> rfl

end DeviceBinding.SharedShaReplay.ShakeFork

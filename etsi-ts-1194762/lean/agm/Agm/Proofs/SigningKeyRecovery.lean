-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.SigningPublicHash
import Agm.Proofs.R2Step
import Agm.Proofs.BindBound

/-! # The key-recovery reduction for the public signing-hash query hop

The reduction simulates its own public scalar table. Every signature request
is forwarded to the external AGM signing experiment. It sees only G1 inputs,
BP2 and the issuer's public key when it tests a proposed first scalar.
-/

namespace Agm.Bbs
open OracleComp OracleSpec ENNReal

variable {F G G2 Out : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F]
variable (ip : IssuerParams F) (gv : Nat → G) (x : F)
abbrev SignPort (F G : Type) := unifSpec + signSpec F G

noncomputable def forwardHashClient : QueryImpl (SignHashSpec F G) (StateT (ScalarTable F) (OracleComp (SignPort F G)))
  | .inl n => StateT.lift (liftM ((SignPort F G).query (.inl n)))
  | .inr (.inl a) => fun st => liftM ((readScalar a).run st)
  | .inr (.inr m) => StateT.lift (liftM ((SignPort F G).query (.inr m)))

private noncomputable abbrev externalSigner := QueryImpl.ofLift unifSpec (StateT (ScalarTable F) ProbComp) + signImpl ip gv x

private theorem forwarding_split : QueryImpl.nest forwardHashClient (externalSigner ip gv x) = splitSignHash ip gv x := by
  funext t
  apply StateT.ext
  rintro ⟨pub, secret⟩
  rw [nest_run]
  rcases t with n | (a | m)
  · simp [forwardHashClient, externalSigner, splitSignHash, StateT.run_lift, liftM,
      QueryImpl.ofLift_apply]
  · change _ <$> (simulateQ (externalSigner ip gv x)
      (liftM ((readScalar a).run pub) : OracleComp (SignPort F G) _)).run secret = _
    rw [simulateQ_add_lift_run]
    simp [splitSignHash, StateT.run]
  · change _ <$> (simulateQ (externalSigner ip gv x)
      (do let sig ← (liftM ((SignPort F G).query (.inr m)) : OracleComp (SignPort F G) _)
          pure (sig, pub))).run secret = _
    simp [splitSignHash, externalSigner, StateT.run]
    change _ <$> (((fun a => (a, pub)) <$> signImpl ip gv x m).run secret) = _
    rw [StateT.run_map, Functor.map_map]
    rfl

theorem forwardHashClient_run (p : OracleComp (SignHashSpec F G) Out) (pub secret : ScalarTable F) :
    (simulateQ (externalSigner ip gv x) ((simulateQ forwardHashClient p).run pub)).run secret =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (splitSignHash ip gv x) p).run (pub, secret) := by
  rw [simulateQ_nest', forwarding_split]

variable [AddCommGroup G2] [Module F G2] [DecidableEq G2]

private theorem stoppedKey_sound (base : G2) (hb : base ≠ 0) (p : OracleComp (SignHashSpec F G) Out)
    (st : ScalarTable F × ScalarTable F) :
    ∀ z ∈ support ((simulateQ (splitSignHash ip gv x) (cutAtKey (signingKeyGuess base (x • base)) p)).run st),
      ∀ v, z.1 = .inl v → v = x := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure _ => simp [cutAtKey_pure]
  | query_bind t next ih =>
    rw [cutAtKey_query]
    cases h : signingKeyGuess (F := F) base (x • base) t with
    | some a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, forall_eq]
      intro v hv
      exact (Sum.inl.inj hv).symm.trans (signingKeyGuess_value x base hb t a h)
    | none =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      intro z hz
      obtain ⟨first, _, hrest⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ih first.1 first.2 z hrest

noncomputable def signingHashKeyRecovery {n0 nh : Nat} (base : G2)
    (client : G → (Fin (n0 + nh) → G) → G2 → OracleComp (SignHashSpec F G) Out)
    (g : G) (points : Fin (n0 + nh) → G) (W : G2) : OracleComp (SignPort F G) F :=
  (fun z => z.1.elim id (fun _ => 0)) <$>
    (simulateQ forwardHashClient (cutAtKey (signingKeyGuess base W) (client g points W))).run (fun _ => none)

private theorem forward_hit_le (base : G2) (hb : base ≠ 0) {n0 nh : Nat}
    (client : G → (Fin (n0 + nh) → G) → G2 → OracleComp (SignHashSpec F G) Out)
    (g : G) (points : Fin (n0 + nh) → G) :
    let p := client g points (x • base)
    Pr{let z ← ((simulateQ (splitSignHash ip gv x) (cutAtKey (signingKeyGuess base (x • base)) p)).run
      (fun _ => none, fun _ => none))}[z.1.isLeft] ≤
      Pr{let result ← ((simulateQ (externalSigner ip gv x)
        (signingHashKeyRecovery base client g points (x • base))).run' fun _ => none)}[result = x] := by
  intro p
  unfold signingHashKeyRecovery
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, forwardHashClient_run]
  simp only [prEvent_norm]
  apply prEvent_mono_of_support
  intro z hz hit
  cases h : z.1 with
  | inl v => exact stoppedKey_sound ip gv x base hb p _ z hz v h
  | inr out => simp [h] at hit

private theorem bind_le_pair {A : Type} (draw : ProbComp A) (f g h : A → ProbComp Prop)
    (bound : ∀ a, prEvent (f a) ≤ prEvent (g a) + prEvent (h a)) :
    prEvent (draw >>= f) ≤ prEvent (draw >>= g) + prEvent (draw >>= h) := by
  let _ : MeasurableSpace A := ⊤
  rw [prEvent_bind_lintegral', prEvent_bind_lintegral', prEvent_bind_lintegral']
  exact (MeasureTheory.lintegral_mono bound).trans_eq (MeasureTheory.lintegral_add_left Measurable.of_discrete _)

noncomputable def publicHashSigningTrial (shared : Bool) (n0 nh : Nat) (g : G) (base : G2)
    (client : G → (Fin (n0 + nh) → G) → G2 → OracleComp (SignHashSpec F G) Out) : ProbComp Out := do
  let y ← $ᵗ (Fin (n0 + nh) → F)
  let x ← $ᵗ F
  let points := fun i => y i • g
  let generators := genVal g fun i : Fin n0 => points (Fin.castAdd nh i)
  let p := client g points (x • base)
  if shared then (simulateQ (sharedSignHash ip generators x) p).run' (fun _ => none)
  else (simulateQ (splitSignHash ip generators x) p).run' (fun _ => none, fun _ => none)

/-- Adaptive public signing-hash queries cost at most the success of the
named issuer-key recovery experiment with this explicit forwarding client.
Both games use the same generator and secret-key sampling as KeyRec. -/
theorem publicHashSigningTrial_keyRecovery (n0 nh : Nat) (g : G) (base : G2) (hb : base ≠ 0)
    (client : G → (Fin (n0 + nh) → G) → G2 → OracleComp (SignHashSpec F G) Out) (win : Out → Prop) :
    Pr{let o ← (publicHashSigningTrial ip true n0 nh g base client)}[win o] ≤
      Pr{let o ← (publicHashSigningTrial ip false n0 nh g base client)}[win o] +
      Pr{let b ← (keyRecExperiment ip n0 nh g base (signingHashKeyRecovery base client))}[b = true] := by
  unfold publicHashSigningTrial keyRecExperiment
  simp only [ite_true, Bool.false_eq_true, ite_false, prEvent_norm, decide_eq_true_eq]
  apply bind_le_pair
  intro y
  apply bind_le_pair
  intro secret
  let points := fun i => y i • g
  let generators := genVal g fun i : Fin n0 => points (Fin.castAdd nh i)
  have cut := sharedSigningHash_loss ip generators secret base (client g points (secret • base)) win (fun _ => none)
  have empty : signerTables ip secret (fun _ => none) = (fun _ => none, fun _ => none) := by
    apply Prod.ext
    · funext a
      simp [signerTables, publicSlice]
    · rfl
  rw [empty] at cut
  have recover := forward_hit_le ip generators secret base hb client g points
  simpa only [StateT.run'_eq, prEvent_norm] using cut.trans (add_le_add le_rfl recover)

end Agm.Bbs

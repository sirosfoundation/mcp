-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningPosition

/-! # The initial positional pass keeps exactly the physical signing log

The pass counter advances even when the signer refuses. With no cached cell at
an ordinal at or above the current counter, every signing request is forwarded.
Thus the initial pass appends exactly the same successful responses in the
same order to both logs, including repeated messages. The verifier contributes
only public oracle computations and does not change either log.
-/

namespace DeviceBinding.Signing
open OracleComp OracleSpec Star

variable {H Chal F Msg Point O A B : Type} [DecidableEq H] [Inhabited Chal]
variable [DecidableEq Msg] [Field F] [AddCommGroup Point] [Module F Point] [Fintype F]
variable (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)

local notation "live" => Table.live xModOrder G hash d

private theorem live_pure (a : A) (cache : SigningCache F Msg) (log : Log F Msg) :
    live (pure a : OracleComp (Table.ReplySpec F Msg) A) cache log = pure ((a, cache), log) := by
  simp [Table.live]

private theorem live_bind (P : OracleComp (Table.ReplySpec F Msg) A)
    (next : A → OracleComp (Table.ReplySpec F Msg) B)
    (cache : SigningCache F Msg) (log : Log F Msg) :
    live (P >>= next) cache log = live P cache log >>= fun z => live (next z.1.1) z.1.2 z.2 := by
  simp only [Table.live, simulateQ_bind, StateT.run_bind]

private theorem live_coin (n : Nat) (cache : SigningCache F Msg) (log : Log F Msg) :
    live ((Table.ReplySpec F Msg).query (.inl n)) cache log =
      (fun a => ((a, cache), log)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  simp only [Table.live, simulateQ_spec_query, Table.forward, StateT.run_lift,
    simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, signingCoins_run,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

private theorem live_coinsOpen (P : ProbComp A) (cache : SigningCache F Msg) (log : Log F Msg) :
    live (simulateQ coinsOpen P) cache log = (fun a => ((a, cache), log)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure, live_pure, map_pure]
  | query_bind n next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, coinsOpen, live_bind, map_bind]
      change (live ((Table.ReplySpec F Msg).query (.inl n)) cache log >>= _) = _
      rw [live_coin]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      exact bind_congr fun v => by simpa only [map_eq_bind_pure_comp] using ih v

private theorem live_sign_miss (j : Nat) (msg : Msg) (cache : SigningCache F Msg) (log : Log F Msg)
    (hmiss : cache (j, msg) = none) :
    live ((Table.ReplySpec F Msg).query (.inr (j, msg))) cache log =
      (fun v => ((v, Function.update cache (j, msg) (some v)), (advanceLog (j, log) msg v).2)) <$>
        randomizedSign xModOrder G d (hash msg) := by
  have hforward : (Table.forward (F := F) (Msg := Msg) (.inr (j, msg))).run cache =
      (fun v => (v, Function.update cache (j, msg) (some v))) <$>
        (liftM ((SigningSpec F Msg).query (.inr msg)) : OracleComp (SigningSpec F Msg) _) := by
    change (match cache (j, msg) with | some v => pure (v, cache) | none => _) = _
    rw [hmiss]
    rfl
  simp only [Table.live, simulateQ_spec_query, hforward, simulateQ_map, StateT.run_map]
  rw [signingRequest_run xModOrder G hash d msg log, Functor.map_map]
  rfl

omit [DecidableEq Msg] [Field F] [AddCommGroup Point] [Module F Point] [Fintype F] in
private theorem signedProgram_public {n : Nat} (c : Fin n → Chal) (t : (ProverSpec H Chal).Domain)
    (next : (ProverSpec H Chal).Range t → OracleComp (WithSigner H Chal F Msg) O)
    (st : PosState H Chal) (pass : PassLog F Msg) :
    signedPosProgram c ((liftM ((WithSigner H Chal F Msg).query (.inl t)) :
      OracleComp (WithSigner H Chal F Msg) _) >>= next) st pass =
      (simulateQ coinsOpen (posEval c (liftImpl t) st) >>= fun z =>
        signedPosProgram c (next z.1) z.2 pass) := by
  simp only [signedPosProgram, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  change ((fun a => (a.1, a.2, pass)) <$> simulateQ coinsOpen (posEval c (liftImpl t) st)) >>= _ = _
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

omit [DecidableEq Msg] [Field F] [AddCommGroup Point] [Module F Point] [Fintype F] in
private theorem signedProgram_signing {n : Nat} (c : Fin n → Chal) (msg : Msg)
    (next : Option (Signature F) → OracleComp (WithSigner H Chal F Msg) O)
    (st : PosState H Chal) (pass : PassLog F Msg) :
    signedPosProgram c ((liftM ((WithSigner H Chal F Msg).query (.inr msg)) :
      OracleComp (WithSigner H Chal F Msg) _) >>= next) st pass =
      ((liftM ((Table.ReplySpec F Msg).query (.inr (pass.1, msg))) :
        OracleComp (Table.ReplySpec F Msg) _) >>= fun v =>
        signedPosProgram c (next v) st (advanceLog pass msg v)) := by
  simp only [signedPosProgram, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  change ((fun v => (v, st, advanceLog pass msg v)) <$>
    (liftM ((Table.ReplySpec F Msg).query (.inr (pass.1, msg))) :
      OracleComp (Table.ReplySpec F Msg) _)) >>= _ = _
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

/-- The suffix of the ordinal-indexed table that has yet to be visited in this pass. -/
def UnseenSigningSuffix (cache : SigningCache F Msg) (j : Nat) : Prop :=
  ∀ n, j ≤ n → ∀ msg, cache (n, msg) = none

omit [DecidableEq H] [Inhabited Chal] [Field F] [AddCommGroup Point] [Module F Point] [Fintype F] in
private theorem advanceUnseen {cache : SigningCache F Msg} {j : Nat}
    (h : UnseenSigningSuffix cache j) (msg : Msg) (v : Option (Signature F)) :
    UnseenSigningSuffix (Function.update cache (j, msg) (some v)) (j + 1) := by
  intro n hn key
  have hne : (n, key) ≠ (j, msg) := fun he => (by omega : n ≠ j) (congrArg Prod.fst he)
  rw [Function.update_of_ne hne, h n (by omega) key]

/-- Every execution of a first positional prover pass preserves equality of the two logs.
    Signer refusal and successful repeated messages both advance the ordinal. -/
theorem signedPosProgram_live_log_agree {n : Nat} (c : Fin n → Chal)
    (P : OracleComp (WithSigner H Chal F Msg) O)
    (st : PosState H Chal) (pass : PassLog F Msg) (cache : SigningCache F Msg) (log : Log F Msg)
    (hcache : UnseenSigningSuffix cache pass.1) (hlog : pass.2 = log)
    (z : ((O × SignedPosState H Chal F Msg) × SigningCache F Msg) × Log F Msg)
    (hz : z ∈ support (live (signedPosProgram c P st pass) cache log)) :
    z.1.1.2.2.2 = z.2 ∧ UnseenSigningSuffix z.1.2 z.1.1.2.2.1 := by
  induction P using OracleComp.inductionOn generalizing st pass cache log z with
  | pure o =>
      simp only [signedPosProgram, simulateQ_pure, StateT.run_pure, live_pure,
        support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨hlog, hcache⟩
  | query_bind t next ih =>
      cases t with
      | inl t =>
          rw [signedProgram_public, live_bind, live_coinsOpen, bind_map_left, mem_support_bind_iff] at hz
          obtain ⟨row, _, hrow⟩ := hz
          exact ih row.1 row.2 pass cache log hcache hlog z hrow
      | inr msg =>
          rw [signedProgram_signing, live_bind, live_sign_miss _ _ _ _ _ _ _ _
            (hcache pass.1 (Nat.le_refl _) msg), bind_map_left, mem_support_bind_iff] at hz
          obtain ⟨reply, _, hr⟩ := hz
          have hnext : (advanceLog pass msg reply).2 = (advanceLog (pass.1, log) msg reply).2 := by
            cases pass
            cases hlog
            rfl
          exact ih reply st (advanceLog pass msg reply) (Function.update cache (pass.1, msg) (some reply))
            (advanceLog (pass.1, log) msg reply).2 (advanceUnseen hcache msg reply) hnext z hr

variable {m : Nat} {Stmt Proof Commit : Fin m → Type}

/-- The per-run log tested for original freshness is exactly the external signer's log,
    including chronological order and multiplicity, at the end of the first verified pass. -/
theorem signedPosRun_originalLog_eq (S : StarSetting m Stmt Proof Commit H Chal O)
    (P : OracleComp (WithSigner H Chal F Msg) O) (q : Nat) (c : Fin (q + m) → Chal)
    (z : (RunOut m q (O × Log F Msg) × SigningCache F Msg) × Log F Msg)
    (hz : z ∈ support (live (signedPosRun S P q c) (fun _ => none) [])) :
    z.1.1.out.2 = z.2 := by
  unfold signedPosRun at hz
  rw [live_bind, mem_support_bind_iff] at hz
  obtain ⟨r, hr, hz⟩ := hz
  have he := (signedPosProgram_live_log_agree xModOrder G hash d c P ((∅, []), 0) (0, [])
    (fun _ => none) [] (fun _ _ _ => rfl) rfl r hr).1
  let out := (r.1.1.1, r.1.1.2.2.2)
  let L : StarSetting m Stmt Proof Commit H Chal (O × Log F Msg) := loggedSetting S
  let lookups := seqFin fun i => ((VSpec H Chal).query (.inr ((), L.hashOf i out)) : OracleComp (VSpec H Chal) Chal)
  let finish := fun v : (Fin m → Chal) × PosState H Chal => runOut L q ((out, v.1), v.2.1)
  change z ∈ support (live (simulateQ coinsOpen (finish <$> posEval c lookups r.1.1.2.1)) r.1.2 r.2) at hz
  rw [live_coinsOpen, Functor.map_map, support_map] at hz
  obtain ⟨x, _, rfl⟩ := hz
  exact he

end DeviceBinding.Signing

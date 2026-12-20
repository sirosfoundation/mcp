-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningProver
import DeviceBinding.SigningAverage

/-! # Positional socket replay with a signing port

Each positional run uses the socket's existing oracle cache, query order and
verifier lookup. Signing calls are relayed at their actual point in the prover
program. A fixed signing reply table specializes the open program to `Star.posRun`.
-/

namespace DeviceBinding.Signing
open OracleComp OracleSpec Star

variable {H Chal F Msg O A B : Type} [DecidableEq H] [Inhabited Chal]

abbrev PosState (H Chal : Type) := FiatShamir.Fork.SimState Unit H Chal × Nat

/-- Execute just the public-oracle effects of a positional run using the original implementations. -/
noncomputable def posEval {n : Nat} (c : Fin n → Chal) (P : OracleComp (VSpec H Chal) A)
    (s : PosState H Chal) : ProbComp (A × PosState H Chal) :=
  (fun z => (z.1.1,z.1.2,z.2)) <$> (simulateQ (posImpl c)
    ((simulateQ (FiatShamir.Fork.unifForward Unit H Chal + FiatShamir.Fork.roImpl Unit H Chal) P).run s.1)).run s.2

@[simp] private theorem posEval_pure {n} (c : Fin n → Chal) (a : A) (s : PosState H Chal) :
    posEval c (pure a) s = pure (a,s) := by simp [posEval]

private theorem posEval_bind {n} (c : Fin n → Chal) (P : OracleComp (VSpec H Chal) A)
    (next : A → OracleComp (VSpec H Chal) B) (s : PosState H Chal) :
    posEval c (P >>= next) s = posEval c P s >>= fun x => posEval c (next x.1) x.2 := by
  simp [posEval, StateT.run_bind, map_bind, bind_map_left]

def coinsOpen : QueryImpl unifSpec (OracleComp (Table.ReplySpec F Msg)) :=
  fun n => (Table.ReplySpec F Msg).query (.inl n)

theorem fixed_coins (tab : Nat × Msg → Option (Signature F)) (P : ProbComp A) :
    simulateQ (Table.fixed tab) (simulateQ coinsOpen P) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, coinsOpen, Table.fixed]
    exact bind_congr ih

abbrev SignedPosState (H Chal F Msg : Type) := PosState H Chal × PassLog F Msg

/-- Interpret the base public and signing ports inside a positional pass. -/
noncomputable def signedPosImpl {n} (c : Fin n → Chal) : QueryImpl (WithSigner H Chal F Msg)
    (StateT (SignedPosState H Chal F Msg) (OracleComp (Table.ReplySpec F Msg))) :=
  fun t => match t with
    | .inl q => fun s => (fun a => (a.1,a.2,s.2)) <$>
        simulateQ coinsOpen (posEval c (liftImpl q) s.1)
    | .inr msg => fun s => (fun v => (v,s.1,advanceLog s.2 msg v)) <$>
        (Table.ReplySpec F Msg).query (.inr (s.2.1,msg))

/-- Execute the prover up to its output, with signing addresses still visible to a live caller. -/
noncomputable def signedPosProgram {n} (c : Fin n → Chal) (P : OracleComp (WithSigner H Chal F Msg) O)
    (s : PosState H Chal) (j : PassLog F Msg) : OracleComp (Table.ReplySpec F Msg) (O × SignedPosState H Chal F Msg) :=
  (simulateQ (signedPosImpl c) P).run (s,j)

private theorem fixed_signedPosProgram {n} (c : Fin n → Chal) (tab : Nat × Msg → Option (Signature F))
    (P : OracleComp (WithSigner H Chal F Msg) O) (s : PosState H Chal) (j : PassLog F Msg) :
    simulateQ (Table.fixed tab) (signedPosProgram c P s j) =
      (fun z => (z.1.1,z.2,z.1.2)) <$>
        posEval c (liftProver ((simulateQ (fixedSignerImpl tab) P).run j)) s := by
  induction P using OracleComp.inductionOn generalizing s j with
  | pure a => simp [signedPosProgram, liftProver]
  | query_bind t next ih =>
    simp only [signedPosProgram, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    cases t with
    | inl t =>
      simp only [signedPosImpl, StateT.run, simulateQ_map, fixed_coins, bind_map_left]
      have hLift : StateT.lift (m := OracleComp (Star.ProverSpec H Chal))
          ((Star.ProverSpec H Chal).query t) j =
          (((Star.ProverSpec H Chal).query t : OracleComp (Star.ProverSpec H Chal) _) >>= fun v => pure (v,j)) := rfl
      simp only [fixedSignerImpl, hLift, liftProver, simulateQ_bind, simulateQ_spec_query,
        posEval_bind, pure_bind, map_bind, bind_assoc]
      apply bind_congr
      intro v
      exact ih v.1 v.2 j
    | inr msg =>
      simp only [signedPosImpl, StateT.run, simulateQ_map, simulateQ_spec_query, Table.fixed,
        map_pure, pure_bind]
      simpa only [fixedSignerImpl, StateT.run, pure_bind] using ih (tab (j.1,msg)) s (advanceLog j msg (tab (j.1,msg)))

private theorem posEval_map {n} (c : Fin n → Chal) (P : OracleComp (VSpec H Chal) A)
    (f : A → B) (s : PosState H Chal) :
    posEval c (f <$> P) s = (fun z => (f z.1,z.2)) <$> posEval c P s := by
  simp [posEval, StateT.run_map, Functor.map_map]

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type}

/-- Read the verifier keys in slot order after a complete positional prover. -/
noncomputable def posTail (S : StarSetting m Stmt Proof Commit H Chal O)
    (q : ℕ) (c : Fin (q+m) → Chal) (o : O) (s : PosState H Chal) : ProbComp (RunOut m q O) :=
  (fun z => runOut S q ((o,z.1),z.2.1)) <$> posEval c (seqFin fun i =>
    ((VSpec H Chal).query (.inr ((),S.hashOf i o)) : OracleComp (VSpec H Chal) Chal)) s

private theorem posRun_split (S : StarSetting m Stmt Proof Commit H Chal O)
    (q : Nat) (c : Fin (q+m) → Chal) (P : OracleComp (ProverSpec H Chal) O) :
    posRun S P q c = (posEval c (liftProver P) ((∅,[]),0) >>= fun z => posTail S q c z.1 z.2) := by
  have h : posRun S P q c = (fun z => runOut S q (z.1,z.2.1)) <$>
        posEval c (proveVerify S P) ((∅,[]),0) := by
    simp [posRun, liveRun, posEval, Functor.map_map]
  rw [h]
  simp only [proveVerify, posEval_bind, map_bind, bind_pure_comp, posEval_map, Functor.map_map, posTail]

/-- One complete public challenge-vector run. The signer is addressed lazily after any
preceding challenge and private-coin effects, and the verifier queries the original locations. -/
noncomputable def signedPosRun (S : StarSetting m Stmt Proof Commit H Chal O)
    (P : OracleComp (WithSigner H Chal F Msg) O) (q : Nat) (c : Fin (q+m) → Chal) :
    OracleComp (Table.ReplySpec F Msg) (RunOut m q (O × Log F Msg)) := do
  let (o,s,j) ← signedPosProgram c P ((∅,[]),0) (0,[])
  simulateQ coinsOpen (posTail (loggedSetting S) q c (o,j.2) s)

/-- A fixed signing response table gives the *same oracle program* as the existing socket
positional run, before fixing its private random tape. -/
theorem signedPosRun_fixed (S : StarSetting m Stmt Proof Commit H Chal O)
    (P : OracleComp (WithSigner H Chal F Msg) O) (q : Nat) (c : Fin (q+m) → Chal)
    (tab : Nat × Msg → Option (Signature F)) :
    simulateQ (Table.fixed tab) (signedPosRun S P q c) =
      posRun (loggedSetting S) (fixedSignerProver tab P) q c := by
  rw [signedPosRun, simulateQ_bind, fixed_signedPosProgram, posRun_split]
  simp only [bind_map_left, fixed_coins, fixedSignerProver, liftProver, simulateQ_map,
    posEval_map]

private theorem coinsOpen_noSigning (P : ProbComp A) :
    IsQueryBoundP (simulateQ (coinsOpen (F := F) (Msg := Msg)) P) (fun t => t.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind n next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    have hc : IsQueryBoundP (coinsOpen (F := F) (Msg := Msg) n) (fun t => t.isRight = true) 0 :=
      (isQueryBoundP_query_iff (spec := Table.ReplySpec F Msg) (fun t => t.isRight = true) (.inl n) 0).2 (by simp)
    exact isQueryBoundP_bind hc (fun v _ => ih v)

/-- The public oracle and the verifier never add signing queries to the per-pass budget. -/
theorem signedPosRun_budget (S : StarSetting m Stmt Proof Commit H Chal O)
    (P : OracleComp (WithSigner H Chal F Msg) O) (q : Nat) (c : Fin (q+m) → Chal)
    (per : Nat) (hq : IsQueryBoundP P (fun t => t.isRight = true) per) :
    IsQueryBoundP (signedPosRun S P q c) (fun t => t.isRight = true) per := by
  unfold signedPosRun
  refine isQueryBoundP_bind (m := 0) ?_ (fun _ _ => coinsOpen_noSigning _)
  unfold signedPosProgram
  apply IsQueryBoundP.simulateQ_run_StateT_of_step hq
  intro t st
  rcases t with p | msg
  · change IsQueryBoundP ((fun a => (a.1,a.2,st.2)) <$> simulateQ coinsOpen (posEval c (liftImpl p) st.1)) _ 0
    rw [isQueryBoundP_map_iff]
    exact coinsOpen_noSigning _
  · change IsQueryBoundP ((fun v => (v,st.1,advanceLog st.2 msg v)) <$>
        ((Table.ReplySpec F Msg).query (.inr (st.2.1,msg)) : OracleComp (Table.ReplySpec F Msg) _)) _ 1
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

end DeviceBinding.Signing

-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.WordReader
import Socket.Credential.OnlineGame

/-! # Retained presentation without a prover-supplied answer vector

Append one real lookup per position to a prover. The verifier then
sees exactly these cached responses. This preserves the entire
original law, including refusals, earlier entries and repeated keys,
and gives the additional query charge on the extended program. -/

namespace Socket.Credential.Decoration

open OracleComp OracleSpec Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {H Chal Out Msg Nonce R₁ R₂ PK : Type} {L m : ℕ}

def append (key : Out → Fin m → H)
    (P : OracleComp (ProverSpec H Chal) Out) :
    OracleComp (ProverSpec H Chal) (Out × (Fin m → Chal)) := do
  let o ← P
  let a ← WordReader.collect (key o)
  pure (o,a)

def client (key : Out → Fin m → H)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out PK L) :
    UnfAdv H Chal R₂ R₁ Msg Nonce (Out × (Fin m → Chal)) PK L where
  St := A.St
  phase1 := A.phase1
  phase2 st n := append key (A.phase2 st n)

theorem calls (key : Out → Fin m → H)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out PK L) (q : ℕ)
    (bound : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q) :
    ∀ st n, IsQueryBoundP ((client key A).phase2 st n) (· matches .inr _) (q+m) := by
  intro st n
  refine isQueryBoundP_bind (bound st n) (fun o _ => ?_)
  exact isQueryBoundP_bind (m := 0) (WordReader.calls (R := Chal) (key o))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

variable [DecidableEq H] [SampleableType Chal]

/-- The two steps of the ordinary phase. The verifier reads from the
very same state the raw prover left. -/
def original (key : Out → Fin m → H) (σ : Cache H Chal)
    (P : OracleComp (ProverSpec H Chal) Out) : ProbComp (Out × (Fin m → Chal)) := do
  let (o,c) ← (simulateQ roImpl P).run σ
  let (a,_) ← (seqFin fun i => roStep (key o i)).run c
  pure (o,a)

theorem append_law {Stmt Proof Commit : Fin m → Type}
    (S : StarSetting m Stmt Proof Commit H Chal (Out × (Fin m → Chal)))
    (key : Out → Fin m → H) (hk : ∀ o a i, S.hashOf i (o,a) = key o i)
    (σ : Cache H Chal) (P : OracleComp (ProverSpec H Chal) Out) :
    game2 S σ (append key P) = (fun z => (z,z.2)) <$> original key σ P := by
  simp only [game2,append,original,simulateQ_bind,StateT.run_bind,
    map_eq_bind_pure_comp,bind_assoc,pure_bind]
  apply bind_congr
  rintro ⟨o,c⟩
  have E := WordReader.respond_law S c (key o) (fun a => (o,a)) (hk o)
  rw [WordReader.steps] at E
  simpa only [game2,simulateQ_bind,StateT.run_bind,map_eq_bind_pure_comp,bind_assoc,
    pure_bind,Function.comp_apply] using E

variable {F G T : Type} {P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal (Out × (Fin (P+1) → Chal))}
  [SampleableType Nonce] (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (key : Out → Fin (P+1) → H)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)

/-- Actual issuance, the original successful raw log, verification
nonce, undecorated packet and answers. All outcomes are retained. -/
noncomputable def play :
    ProbComp (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) := do
  let k ← J.keyGen
  let (st, σ, log) ← (simulateQ (J.onlinePhase k X.frame.enc X.frame.admits)
    (A.phase1 (I.pk k))).run ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => (k,log,n,r)) <$> original key σ (A.phase2 st n)

def copy (z : I.Key × List (Fin L → Msg) × Nonce × Out × (Fin m → Chal)) :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2,z.2.2.2.2)

theorem original_law (hk : ∀ o a i, S.hashOf i (o,a) = key o i) :
    X.onlineOriginal J (client key A) = (copy (I := I)) <$> play X J key A := by
  simp only [Pair.onlineOriginal,Pair.onlineStart,play,map_eq_bind_pure_comp,bind_assoc,pure_bind]
  apply bind_congr
  intro k
  apply bind_congr
  rintro ⟨st,c,log⟩
  apply bind_congr
  intro n
  simp only [client,append_law S key hk,map_eq_bind_pure_comp,bind_assoc]
  rfl

end Socket.Credential.Decoration

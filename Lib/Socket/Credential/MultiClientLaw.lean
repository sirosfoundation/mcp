-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiClient

/-! Run the public procedure in the existing online challenger. Its private
ledger is retained in the equality, including on an early stop. -/
namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal
variable {F R₁ R₂ D Q Y A B : Type} {L n : ℕ} {I : Scheme F L}
    (J : FreshSigner I R₁ R₂ D) (key : I.Key)
local notation "SP" => (unifSpec + Issuance.Send F R₁ R₂ L)

def reply (m : Fin L → F) : ProbComp (Option (R₁ × R₂)) :=
  (fun t => J.returns key t m) <$> J.draw key

theorem privateCoins {X : Type} (p : ProbComp X) (l : List (Fin L → F)) :
    (simulateQ (J.online key) (liftComp p SP)).run l =
      (fun x => (x,l)) <$> p := by
  induction p using OracleComp.inductionOn generalizing l with
  | pure x => simp
  | query_bind t f ih =>
    simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
    have hq : (simulateQ (J.online key) (liftComp (liftM (unifSpec.query t) : ProbComp _)
        SP)).run l = (fun x => (x,l)) <$> liftM (unifSpec.query t) := by
      simp only [liftComp_query]
      change (simulateQ (J.online key)
        (liftM ((SP).query (.inl t)))).run l = _
      rw [simulateQ_spec_query]
      simp [FreshSigner.online]
    rw [hq, bind_map_left, map_bind]
    exact bind_congr fun x => ih x l

variable (grant : (Fin L → F) → ProbComp Bool)
    (mock : (Fin L → F) → Q → ProbComp Y) (finish : A → ProbComp B)
local notation "EndF" => (fun a l => (fun x => (x,l)) <$> finish a)

theorem projection {a : Fin n → Option (Fin L → F)}
    (z : Tree n (Fin L → F) (R₁ × R₂) Q Y A a) (l : List (Fin L → F)) :
    (simulateQ (J.online key) (client grant mock finish z)).run l =
      delayed (reply J key) grant mock EndF z l := by
  induction z generalizing l with
  | done a => rw [client,delayed,privateCoins]
  | toss _ _ ih | «show» _ _ _ _ _ ih =>
    rw [client,delayed,simulateQ_bind,StateT.run_bind,privateCoins,bind_map_left]
    exact bind_congr fun x => ih x l
  | enroll _ _ _ _ _ ih jh =>
    rw [client,delayed,simulateQ_bind,StateT.run_bind,privateCoins,bind_map_left]
    apply bind_congr
    intro b
    cases b
    · exact jh l
    · exact ih l
  | issue m k ih =>
    rw [client,delayed,simulateQ_bind,StateT.run_bind,simulateQ_spec_query]
    simp only [FreshSigner.online, StateT.run, bind_assoc, pure_bind,reply,bind_map_left]
    apply bind_congr
    intro t
    exact ih _ _
  | reveal i m hv fallback k ih =>
    rw [client,delayed,simulateQ_bind,StateT.run_bind,simulateQ_spec_query]
    simp only [FreshSigner.online, StateT.run, bind_assoc, pure_bind,reply,bind_map_left]
    apply bind_congr
    intro t
    cases J.returns key t m with
    | none => exact privateCoins J key (finish fallback) l
    | some x => exact ih x (m::l)

end Socket.Credential.MultiUser.Tree

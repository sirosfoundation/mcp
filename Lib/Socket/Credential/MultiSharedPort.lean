-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiRefusal
import Socket.Credential.ExposureService

/-! Both live services keep the wallet and verifier tables private. A requester sees the submitted packet and the verification result, or the prescribed refusal. -/
namespace Socket.Credential.MultiUser
open Socket.Credential Star Socket OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


variable {H V M R N O : Type}
open Classical in
noncomputable def occupied (t : Cache H V) :=
  if h : ∃ n, CacheSize t n then Nat.find h else 0

theorem least {t : Cache H V} {n : ℕ} (h : CacheSize t n) :
    CacheSize t (occupied t) ∧ occupied t ≤ n := by
  classical
  have E : ∃ b, CacheSize t b := ⟨n,h⟩
  rw [occupied,dite_eq_left E]
  exact ⟨Nat.find_spec E,Nat.find_min' E h⟩

variable [DecidableEq H] [SampleableType V]
abbrev shared (H V N O R : Type) [DecidableEq H] [SampleableType V]
    (admit ready : M → Prop) : Port where
  Message := M
  Signature := R
  Address := H
  Word := V
  Nonce := N
  Table := Cache H V
  Delivery := Option (Exposure.Output H V O)
  Notice := Option (Option O × Option Bool)
  admit := admit
  ready := ready
  read x t := (Socket.roStep x).run t
  visible y := y.map fun z => (z.1.1,z.2)

theorem read_bound (x : H) (t : Cache H V) (b : ℕ) (h : CacheSize t b)
    (y : V × Cache H V) (hy : y ∈ support ((roStep x).run t)) :
    CacheSize y.2 (b+1) := by
  obtain ⟨l,hl,hm⟩ := h
  exact ⟨x :: l, by simp; omega, fun z hz =>
    (roStep_support x t y hy z hz).elim (fun e => e ▸ List.mem_cons_self)
      (fun hh => List.mem_cons_of_mem _ (hm z hh))⟩

end Socket.Credential.MultiUser

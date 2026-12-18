-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Attribution
import Socket.Credential.HolderScan

/-!
Reuse Frame.attribution for a holder-bound credential. The challenger
keeps the successful rows for one issuer and domain. The credential
profile supplies the holder projection of the recovered authenticator
and proves that it is the holder point used in authentication.
-/
namespace Socket.Credential.Frame

open Classical
variable {F G Msg Out H Row : Type} {L P : ℕ} {I : Scheme F L}
  (X : Frame I G Msg Out P) (subject : Row → H) (raw : Row → Fin L → Msg)
  (log : List Row)

/-- Filtering by holder before the existing scan returns exactly the raw
vector of the first matching original record. -/
theorem holder_scan (h : H) (m : Fin L → F) :
    (HolderScan.scan subject raw (fun M => X.enc ∘ M) log h m).map raw =
      X.scan (HolderScan.forHolder subject raw log h) m := by
  rw [HolderScan.scan_projection]
  unfold scan
  apply congrArg (fun p : (Fin L → Msg) → Bool =>
    (HolderScan.forHolder subject raw log h).find? p)
  funext M
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans decide_eq_true_iff.symm)

variable [Field F] [AddCommGroup G] [Module F G]

/-- After a successful core read, score the joint identifier. Either one
actual row explains the submission, a verified holder and vector are fresh
together, or one of the original collision or reader alternatives occurs.
The theorem does not require either a successful match or a unique row. -/
theorem holder_attribution (who : I.Auth → H) (k : I.Key) (o : Out)
    (v : Vector F L I.Auth) (r : X.Results)
    (logged : ∀ a ∈ log, X.admits (raw a))
    (link : ∀ M, X.admits M → X.Linked M o)
    (bound : X.BoundTo k o) (w : X.Wired o)
    (hc : X.CoreHolds k o (.inl v)) (hp : X.PluginsHold o r) :
    (∃ a, HolderScan.scan subject raw (fun M => X.enc ∘ M) log
        (who v.witness) v.values = some a ∧
      a ∈ log ∧ subject a = who v.witness ∧ X.enc ∘ raw a = v.values ∧
      X.Explains k o (.inl v) r (raw a)) ∨
    (I.verifies k (I.domain (I.pk k)) v.values v.witness ∧
      (who v.witness, v.values) ∉ log.map (fun a => (subject a, X.enc ∘ raw a))) ∨
    X.Collision o (HolderScan.forHolder subject raw log (who v.witness)) ∨
    X.Alternative k o (.inl v) r := by
  have adm : ∀ M ∈ HolderScan.forHolder subject raw log (who v.witness), X.admits M := by
    intro M hM
    obtain ⟨a, ha, _, rfl⟩ :=
      (HolderScan.mem_forHolder subject raw log (who v.witness) M).mp hM
    exact logged a ha
  rcases X.attribution k o (.inl v) r _ adm link bound w hc hp with
    ⟨v', M, eq, found, _, good⟩ | ⟨v', eq, valid, fresh⟩ | col | alt
  · have same : v' = v := (Sum.inl.inj eq).symm
    subst v'
    rw [← X.holder_scan subject raw log] at found
    obtain ⟨a, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨ha, subj, vals⟩ := HolderScan.scan_some subject raw (fun m => X.enc ∘ m)
      log (who v.witness) v.values hit
    exact .inl ⟨a, hit, ha, subj, vals, good⟩
  · have same : v' = v := (Sum.inl.inj eq).symm
    subst v'
    exact .inr (.inl ⟨valid, (HolderScan.fresh_projection subject raw
      (fun m => X.enc ∘ m) log (who v.witness) v.values).mp fresh⟩)
  · exact .inr (.inr (.inl col))
  · exact .inr (.inr (.inr alt))

end Socket.Credential.Frame

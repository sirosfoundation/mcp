-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestIssuerRead
import DeviceBinding.SharpHonestWarmPrefix
import DeviceBinding.SharpProfileAfterKey

/-! The capped holder and the signing-prefix client see the same
enrollment distribution, with an earlier actual DATE read indexed
by the installed public parameters. No conditioning on issuance or
presentation success and no identification of the post-nonce clients. -/

namespace DeviceBinding.SharpDate.Honest.Online.IssuerRead
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable [DecidableEq Address]

private theorem at_key (r : Registration ℕ) (plan : Plan ℕ) (k : BLSScalarˣ)
    (ok : r.Covered plan (r.parameters k)) :
    let q := r.parameters k
    challenge q k (r.policy q) (r.cappedHolder plan) =ᵈ
      (fun z => (clipOutput z.1,z.2)) <$> challenge q k (r.policy q) (r.replayHolder plan) := by
  let q := r.parameters k
  obtain ⟨v,hv⟩ := ok
  dsimp only
  rw [Replay.challenge_at q k (r.policy q) (r.cappedHolder plan)
        (capClient q (r.policy q) (plan.range q) plan.hash r.cyclic
          (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)) rfl,
      Replay.challenge_at q k (r.policy q) (r.replayHolder plan)
        (replayClient q (r.policy q) (plan.range q) plan.hash r.cyclic
          (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)) rfl]
  exact client_clipped q k (r.policy q) (plan.range q) plan.hash r.cyclic
    (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)
    v (r.setup k) hv

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "S" => Profile.Prefix.scope (Warm.rules hash)

theorem at_issuer (k : BLSScalarˣ) (prior : Table) :
    let p := (R).parameters k
    let l := (R).policy p
    let holder := Privacy.Sampled.plan (S prior) I
    (fun z => (k,z.2.head?.map Entry.reply,prior,z.2)) <$>
        challenge p k l ((R).cappedHolder holder) =ᵈ (do
      let e ← $ᵗ BLSScalar
      let a := issue p k l 1 b.g e
      pure (k,a.map Entry.reply,prior,a.toList)) := by
  let plan := Privacy.Sampled.plan (S prior) I
  have ok : (R).Covered plan ((R).parameters k) := ⟨1,Branch.admitted b k⟩
  refine ((at_key (R) plan k ok).map _).trans ?_
  rw [Functor.map_map]
  exact Warm.at_issuer b hash k prior

noncomputable def runs : ProbComp (Profile.Prefix.Trial FieldWord ℕ) :=
  Profile.AfterKey.after (pure ()) (fun _ => R)
    (fun p => (roStep (cell b hash old p)).run (fun _ => none))
    (fun r k prior =>
      let p := r.parameters k
      challenge p k (r.policy p) (r.cappedHolder (Privacy.Sampled.plan (S prior) I)))

theorem prefix_marginal :
    Warm.project <$> runs b hash old =ᵈ (R).beginRun (ask b hash old) := by
  rw [runs,Profile.AfterKey.after,sampled_law]
  simp only [pure_bind,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨word,prior⟩
  exact at_issuer b hash k prior

end DeviceBinding.SharpDate.Honest.Online.IssuerRead

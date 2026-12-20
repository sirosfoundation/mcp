-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixLive
import Socket.Credential.MultiExtra

/-! An auxiliary query is made first. On refusal run the public second phase on the initial state with no table rows. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters)

section
variable (cfg : BbsDatePm.Config 6 2 2 BLSScalar)
  (A : UnfAdv Addr FieldWord BLSScalar BlsG1 BLSScalar Challenge Submitted
    (ConfiguredBbsPublicKey cfg.setup) 6)
  {n : ℕ} (ok : Record → Prop) (a : Schedule ok n A.St)
  (pub : Record → Nonce → Published) (q : ℕ)
local notation "SP" => unifSpec + Issuance.Send BLSScalar BlsG1 BLSScalar 6
noncomputable def finish (z : (interface ok).End A.St) :=
  Prod.fst <$> BbsShows.read e cfg A q (z.1,z.2.1)

noncomputable def proceed (m : Record) (r : Option Reply) :
    OracleComp (SP) (ExtOut Submitted (BbsDatePm.ScalarProofs (cfg.ports e))) :=
  match fromReply cfg.setup.generators cfg.issuer.domain m r with
  | none => liftComp (finish e cfg A ok q (a.first,fun _ => none,[])) (SP)
  | some t => Tree.client grant (publicShow e pub t) (finish e cfg A ok q) (plan ok a)

noncomputable def reporter (_ : ConfiguredBbsPublicKey cfg.setup) :=
  Tree.extra (auxiliary cfg.setup.generators cfg.issuer.domain) (proceed e cfg A ok a pub q)

theorem calls (pk : ConfiguredBbsPublicKey cfg.setup) :
    IsQueryBoundP (reporter e cfg A ok a pub q pk) (fun u => u.isRight = true)
      (a.cap.issues + a.cap.corruptions + 1) := by
  apply Tree.extra_calls
  intro m r
  rw [proceed]
  split
  · exact (Pair.coin_free _).mono (Nat.zero_le _)
  · exact Tree.calls _ _ _ _ _ _ (Port.checked a.steps
      (Port.start (interface ok) n a.first (fun _ => none) a.cap)).2

theorem suffix {I : Scheme BLSScalar 6} (J : FreshSigner I BlsG1 BLSScalar BLSScalar)
    (key : I.Key) (m : Record) (r : Option Reply) (t : List Record) :
    (simulateQ (J.online key) (proceed e cfg A ok a pub q m r)).run t =
      (fun z => (z.1,z.2 ++ t)) <$> Tree.answer (proceed e cfg A ok a pub q) J key m r := by
  rw [Tree.answer,proceed]
  split
  · rw [Tree.privateCoins,Tree.privateCoins,Functor.map_map]; rfl
  · rw [Tree.projection,Tree.projection]
    exact Tree.suffix _ _ _ _ _ [] t
end

end DeviceBinding.BbsShows.Mixed

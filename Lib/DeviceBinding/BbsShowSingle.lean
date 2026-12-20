-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowSample
import Socket.Credential.ExposureRounds

/-! Fixed holder, fresh opening vector and recomputed digest. The public sampler
gets the public route rather than the private holder or issuer exponent. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Addr := BbsDatePm.Addresses
abbrev Packet := BbsDatePm.Packet 6 2 2 BLSScalar
abbrev Submitted := BbsDatePm.Decorated Packet
abbrev Table := Cache Addr FieldWord
abbrev Full := Exposure.Result Addr FieldWord Submitted
abbrev Steps (S : Type) := Exposure.Plan S Addr FieldWord Nonce Submitted

structure Published where
  cfg : BbsDatePm.Config 6 2 2 BLSScalar
  init : cfg.toConfig.Single 5
  recipe : BbsDate.Config.Single.Recipe 2
  nym : BlsG1

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters) (M : Record) (a : BlsG1) (c : BLSScalar)
  (i : Nonce) (t : Table)

local notation "C" => left p i
local notation "S" => template p i M
local notation "W" => DatePm.Ordered.witness p i M a c
local notation "R" => recipe p (M 0) (visibleNym p M)
local notation "V" => BbsDatePm.setting (BbsDatePm.Config.ports (left p i) e) (BbsDatePm.Config.check (left p i))

noncomputable def published (shown : BLSScalar) (name : BlsG1) : Published :=
  ⟨C,template p i (DatePm.Ordered.stripped shown),recipe p shown name,name⟩

noncomputable def attempt : ProbComp Full :=
  recorded V (bbs C S W R (by decide) false (splitCache t))

noncomputable def simulate (u : Published) (aux : Sample) (t : Table) : ProbComp Full :=
  recorded (BbsDatePm.setting (u.cfg.ports e) u.cfg.check)
    ((fun z => (z.1,cache z.2)) <$>
      u.cfg.publicRun u.init u.recipe (by decide) false aux u.nym (splitCache t))

theorem single (aux : Sample) (ok : Ready p i M a c) (valid : aux.Valid p.x)
    (n : ℕ) (size : CacheSize t n) :
    Session.tv (attempt e p M a c i t)
      (simulate e (published p i (M 0) (visibleNym p M)) aux t) ≤
      (n : ℝ≥0∞) / blsOrder := by
  classical
  obtain ⟨l,len,cov⟩ := size
  have bound := privateBbs p i M a c ok aux valid (splitCache t) l.toFinset
    (fun j _ _ h => List.mem_toFinset.mpr (cov j (by rwa [cache_split] at h)))
  let obs := fun z : BbsDatePm.Config.View 6 2 2 BLSScalar => (z.1,cache z.2)
  let check := fun z : TripleReplay.Result Addr Packet => (do
    let r ← replay V z
    pure (z,r) : ProbComp Full)
  refine (Session.postprocess (obs <$> realBbs p i M a c (splitCache t))
    (obs <$> publicBbs p i (M 0) (visibleNym p M) aux (splitCache t)) check).trans ?_
  refine (Independent.distance_map obs _ _).trans (bound.trans ?_)
  exact ENNReal.div_le_div_right (by exact_mod_cast (List.toFinset_card_le l).trans len) _

end DeviceBinding.BbsShows

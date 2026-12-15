-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmState

/-! # Public and private inputs to an adaptive BBS, DATE and PM session

The request fixes a public context, disclosure layout, pseudonym and
mask policy. Only the honest kernels obtain a holder. The public
kernel takes one valid issuer sample for the session. -/

namespace DeviceBinding.BbsDatePm.Repeated
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy
open Config Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

structure Request (L N U k : ℕ) (Msg : Type) where
  cfg : BbsDatePm.Config L N k Msg
  p : cfg.toConfig.Single U
  pos : 1 ≤ k
  direct : Bool
  ny : BlsG1

variable {L N U k : ℕ} {S A Msg : Type}
local notation "Cache₃" => Cache Addresses FieldWord
local notation "Addr" => Addresses
local notation "Query" => Request L N U k Msg
local notation "Y" => Option (Decorated (Packet L N k Msg))
local notation "Steps" => List (Step S Cache₃ Query Y)
local notation "Rounds" => List (Round S Addr FieldWord Query Y)
local notation "Log" => History S Cache₃ Query Y
local notation "Person" => Query → Witness BLSScalar BlsG1 U N
variable (w u : Request L N U k Msg → Witness BLSScalar BlsG1 U N)
    (x : BLSScalar) (aux : IssuerSample BlsG1)

def Eligible (r : Query) : Prop :=
  r.p.Eligible (w r) x ∧ r.cfg.ValidSeed r.p (w r) ∧ r.cfg.nym r.p (w r) = r.ny

def emit (z : View L N k Msg) : Y × Cache₃ := (z.1,cache z.2)

noncomputable def real : Kernel Query Cache₃ Y :=
  fun r t => emit <$> r.cfg.attempt r.p (w r) (r.cfg.sampler r.pos r.direct) (splitCache t)

noncomputable def publicSim : Kernel Query Cache₃ Y :=
  fun r t => emit <$> r.cfg.simulator r.p r.pos r.direct aux r.ny (splitCache t)

noncomputable def price (r : Query) (t : Cache₃) : ℝ≥0∞ :=
  ⨅ s : Finset Addr, ⨅ _ : r.cfg.Covers r.p (splitCache t) s, (s.card : ℝ≥0∞) / blsOrder

theorem price_le (r : Query) (t : Cache₃) {p : Finset Addr}
    (h : r.cfg.Covers r.p (splitCache t) p) :
    price r t ≤ (p.card : ℝ≥0∞) / blsOrder :=
  iInf_le_of_le p (iInf_le_of_le h le_rfl)

theorem price_size (r : Query) (t : Cache₃) (n : ℕ) (ht : CacheSize t n) :
    price r t ≤ (n : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  obtain ⟨l,len,covered⟩ := ht
  have cov : r.cfg.Covers r.p (splitCache t) l.toFinset := by
    intro a _ ha
    rw [cache_split] at ha
    exact List.mem_toFinset.mpr (covered a ha)
  refine (price_le r t cov).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul' (by exact_mod_cast (List.toFinset_card_le l).trans len) le_rfl

theorem single_sim (gen : aux.Valid x)
    (r : Query) (t : Cache₃) (ok : Eligible w x r) :
    tv (real w r t) (publicSim aux r t) ≤ price r t := by
  unfold real publicSim
  rw [← ok.2.2,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  refine (postprocess _ _ _).trans ?_
  exact le_iInf fun _ => le_iInf fun hp =>
    r.cfg.privacy r.p (w r) r.pos r.direct x ok.1 ok.2.1 aux gen _ hp

theorem single_two (r : Query) (t : Cache₃) (ok : Eligible w x r) (ok' : Eligible u x r) :
    tv (real w r t) (real u r t) ≤ price r t := by
  unfold real
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  refine (postprocess _ _ _).trans ?_
  exact le_iInf fun _ => le_iInf fun hp =>
    r.cfg.twoCredentials r.p (w r) r.pos r.direct x ok.1 ok.2.1 (u r) ok'.1 ok'.2.1
      (ok.2.2.trans ok'.2.2.symm) _ hp

theorem real_growth (r : Query) (t : Cache₃) (n : ℕ)
    (ht : CacheSize t n) : ∀ z ∈ support (real w r t), CacheSize z.2 (n+3) := by
  intro z hz
  rw [real,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact r.cfg.real_growth r.p (w r) _ _ hy _ (by rwa [cache_split])

theorem sim_growth (gen : aux.Valid x) (r : Query) (ok : Eligible w x r)
    (t : Cache₃) (n : ℕ) (ht : CacheSize t n) :
    ∀ z ∈ support (publicSim aux r t), CacheSize z.2 (n+3) := by
  intro z hz
  rw [publicSim,← ok.2.2,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact r.cfg.simulator_growth r.p (w r) r.pos r.direct x ok.1 ok.2.1 aux gen _ hy _
    (by rwa [cache_split])

end DeviceBinding.BbsDatePm.Repeated

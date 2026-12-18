-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayAddresses

/-! DATE does not authenticate the entire core front by construction.
These equalities concern the real three addresses, before sampling any
replies. In particular two eligible wallets can differ in their blinded
holder point but use the same DATE query on the same logical table. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p q : Parameters) (d : Request) (n : PluginNonce) (h g : Digest) (o u : Packet)
local notation "F" => front p d n h o.points
local notation "G" => front q d n g u.points

/-- At fixed DATE inputs other than the digest and a changed front, the
two address lists intersect exactly when the two digests agree. -/
theorem shared_date_iff (different : F ≠ G) (pg : p.pg = q.pg)
    (point : o.points.commitment = u.points.commitment) (date : o.date = u.date)
    (i j : Fin 3) :
    key p d n h o i = key q d n g u j ↔ i = 2 ∧ j = 2 ∧
      h p d n o.points.commitment = g q d n u.points.commitment := by
  constructor
  · intro E
    obtain ⟨rfl,_,_,digest,_⟩ := key_overlap p q d d n n h g o u E
    fin_cases i
    · exact (different (Address.holder.inj E).1).elim
    · exact (different (Address.validity.inj E).1).elim
    · exact ⟨rfl,rfl,digest⟩
  · rintro ⟨rfl,rfl,digest⟩
    have same : (F).dateView = (G).dateView :=
      (congrArg₂ (fun C D => DateRangePortStatement.mk C D n) point digest)
    apply (date_key_iff p q d d n n h g o u).mpr
    refine ⟨rfl,same,?_⟩
    rw [same,pg,date]

/-- With the same generator pair and packet, the impact on DATE of a
change in issuer or domain depends on the digest value at these inputs. -/
theorem changed_parameters (changed : p ≠ q) (pg : p.pg = q.pg) (i j : Fin 3) :
    key p d n h o i = key q d n h o j ↔ i = 2 ∧ j = 2 ∧
      h p d n o.points.commitment = h q d n o.points.commitment :=
  shared_date_iff p q d n h h o o (fun E => changed (congrArg Front.params E)) pg rfl rfl i j

variable (H : Address → FieldWord)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (t : Coins) (rho : BLSScalar) (tape : Tape d) (x : BLSScalar)
local notation "W" => wallet p d n h H cyclic w
local notation "V" => verify p d n h H x
local notation "K" => key p d n h

/-- For any eligible draw there is another eligible draw with a distinct
blinded holder point. The digest has no argument for this point. Both
wallet calls verify under the same keyed check and logical table. -/
theorem honest_shared_date (ready : Eligible p d w t rho x) :
    V (W t rho tape) = true ∧
    ∃ r : Coins, Eligible p d w r rho x ∧ V (W r rho tape) = true ∧
      (W t rho tape).points.blinded ≠ (W r rho tape).points.blinded ∧
      ∀ i j, K (W t rho tape) i = K (W r rho tape) j ↔ i = 2 ∧ j = 2 := by
  have alt : ∃ a : BLSScalar, t.shift ≠ a ∧ w.holder + a ≠ 0 := by
    by_cases hz : t.shift = 0
    · refine ⟨w.holder,hz.symm ▸ Ne.symm ready.holder,?_⟩
      rw [← two_mul]
      exact mul_ne_zero (by decide : (2 : BLSScalar) ≠ 0) ready.holder
    · exact ⟨0,hz,by simpa only [add_zero] using ready.holder⟩
  obtain ⟨a,ne,ok⟩ := alt
  let r := { t with shift := a }
  have eligible : Eligible p d w r rho x :=
    ⟨ready.issued,ready.issuer,ready.holder,ok,ready.point,ready.lower,ready.upper⟩
  have diff : (W t rho tape).points.blinded ≠ (W r rho tape).points.blinded :=
    fun E => ne (add_left_cancel (smul_left_injective BLSScalar ready.issued.holderBase E))
  refine ⟨complete p d n h H cyclic w t rho tape x ready, r, eligible,
    complete p d n h H cyclic w r rho tape x eligible, diff, ?_⟩
  intro i j
  have law := shared_date_iff p p d n h h (W t rho tape) (W r rho tape)
    (fun E => diff (congrArg (fun f => f.points.blinded) E)) rfl rfl rfl i j
  exact law.trans ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,rfl⟩⟩

end DeviceBinding.SharpDate.Replay

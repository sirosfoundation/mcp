-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AbstractCommitment

/-! # Perfect hiding with visible commitment parameters

For discrete setup, equality of the joint laws of parameters and
a single commitment implies equality at each supported parameter.
This permits the simulator to commit to a fixed public message on
each coordinate. The proof does not condition on a hidden setup. -/

namespace Socket.Credential.Disclosure.Abstract

open Independent OracleComp OracleSpec ENNReal

variable {F R U G PK A Context : Type} {L N P : ℕ}

namespace Commitment

def exposed (setup : ProbComp U) (read : U → ProbComp G) : ProbComp (U × G) :=
  setup >>= fun u => Prod.mk u <$> read u

theorem exposed_at (setup : ProbComp U) (read : U → ProbComp G) (u : U) (p : G → Prop) :
    Pr{let z ← exposed setup read}[z.1 = u ∧ p z.2] =
      Pr{let a ← setup}[a = u] * Pr{let x ← read u}[p x] := by
  rw [exposed,prEvent_bind_eq_tsum,tsum_eq_single u]
  · rw [prEvent_map]
    simp
  · intro a ha
    rw [prEvent_map]
    simp [ha]

theorem supported_law (setup : ProbComp U) (f g : U → ProbComp G)
    (h : exposed setup f =ᵈ exposed setup g) (u : U) (hu : u ∈ support setup) :
    f u =ᵈ g u := by
  intro p
  have law := h.prEvent_eq (fun z => z.1 = u ∧ p z.2)
  rw [exposed_at, exposed_at] at law
  have pos : 0 < Pr{let a ← setup}[a = u] := (prEvent_pos_iff _ _).mpr ⟨u,hu,rfl⟩
  exact (ENNReal.mul_right_inj pos.ne' (prEvent_ne_top _)).mp law

variable (c : Commitment F R U G)

/-- Include the same public parameters that observers receive with the proofs. -/
def PublicHiding : Prop :=
  ∀ x y, exposed c.setup (fun a => c.apply a x <$> c.coins a) =ᵈ
    exposed c.setup (fun a => c.apply a y <$> c.coins a)

def withDummy (m : F) : Commitment F R U G :=
  { c with dummy := fun a => c.apply a m <$> c.coins a }

theorem public_dummy (h : c.PublicHiding) (defaultMsg : F) (a : U)
    (ha : a ∈ support c.setup) (m : F) :
    c.apply a m <$> c.coins a =ᵈ (c.withDummy defaultMsg).dummy a :=
  supported_law c.setup _ _ (h m defaultMsg) a ha

end Commitment

/-- All commitments in the simulator can use one fixed public message
with independently sampled coins. Overlap creates no extra loss. -/
theorem privacy_public_hiding (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin (P+1) → Type}
    (d : System (R := R) (G := G) (U := U) X S Y)
    (s : Simulator (G := G) (U := U) X S Y) (pk : PK) (defaultMsg : F)
    (δ : Fin (P+1) → ℝ≥0∞)
    (proofs : ∀ a ∈ support c.setup, LocalPrivacy X c d s a pk δ)
    (hide : c.PublicHiding) (w : X.Witness) (h : X.Valid pk w) :
    distance (present X c d pk w) (simulate X (c.withDummy defaultMsg) s pk) ≤ ∑ i, δ i :=
  privacy_of_hiding X (c.withDummy defaultMsg) d s pk δ proofs
    (c.public_dummy hide defaultMsg) w h

end Socket.Credential.Disclosure.Abstract

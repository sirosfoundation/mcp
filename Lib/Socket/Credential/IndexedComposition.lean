-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SharedCoordinates
import Socket.Credential.Attribution

/-! # Composition on signed coordinates

The issuer may guarantee the domain of every module directly, or through
a policy over successful raw records. The first theorem needs no log.
The second obtains one record by scanning the actual successful log.
Both use the same local outputs, including every blinding. -/

namespace Socket.Credential.Frame

variable {F G Msg Out : Type} {L P : ℕ} {I : Scheme F L}
  [Field F] [AddCommGroup G] [Module F G] (X : Frame I G Msg Out P)

/-- With a nonzero blinding generator two distinct openings of one
point must differ in the message. There is no hardness premise here. -/
theorem different_messages {pg : PedGens G} (nonzero : pg.Y1 ≠ 0)
    {d : G} {a c : F × F} (ha : Opens pg d a) (hc : Opens pg d c) (diff : a ≠ c) :
    a.1 ≠ c.1 := by
  intro same
  have rel := (pedRel_of_opens ha hc diff).2
  rw [same, sub_self, zero_smul, zero_add] at rel
  have eq : a.2 - c.2 = 0 := by
    by_contra nz
    apply nonzero
    have h := congrArg (fun D : G => (a.2 - c.2)⁻¹ • D) rel
    simpa only [← mul_smul, inv_mul_cancel₀ nz, one_smul, smul_zero] using h
  exact diff (Prod.ext same (sub_eq_zero.mp eq))

/-- The competing openings come from actual returns, concern distinct
messages, and open a commitment at an in-range wire of the original. -/
def MessageConflict (o : Out) (v : Vector F L I.Auth) (r : X.Results)
    (a c : F × F) : Prop :=
  X.Conflict o v r a c ∧ a.1 ≠ c.1 ∧
  ∃ p, ∃ b ∈ X.wire p o, ∃ d, (X.commitments o)[b]? = some d ∧
    Opens X.pg d a ∧ Opens X.pg d c

theorem conflict_iff_messageConflict (o : Out) (v : Vector F L I.Auth)
    (r : X.Results) (a c : F × F) (wired : X.Wired o) (nonzero : X.pg.Y1 ≠ 0) :
    X.Conflict o v r a c ↔ X.MessageConflict o v r a c := by
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  obtain ⟨p, _, _, _, _, d, mem, ha, hc, diff, _⟩ := h
  rw [(wired p).2] at mem
  obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
  refine ⟨different_messages nonzero ha hc diff, p, b, hb, d, ?_, ha, hc⟩
  have lt := (wired p).1 b hb
  simpa only [List.getD, List.getElem?_eq_getElem lt, Option.getD_some] using
    congrArg some eq

/-- Domain predicates are on the *ordered* input values of each module. -/
def Domains (o : Out) (m : Fin L → F) : Prop :=
  ∀ p, (X.meaning p).iss (X.statement p o) ((X.selectedCoordinates o p).map m)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem domains_iff_linked (M : Fin L → Msg) (o : Out) :
    X.Domains o (X.enc ∘ M) ↔ X.Linked M o := by
  simp only [Domains, Linked, selectedCoordinates, List.map_filterMap]
  rfl

/-- The same credential witness and a single assignment of blindings
explain the core and every ordered module output. -/
def JointWitness (k : I.Key) (o : Out) (v : Vector F L I.Auth) (r : X.Results) : Prop :=
  I.verifies k (I.domain (I.pk k)) v.values v.witness ∧
  (∀ a ∈ X.disclosed o, v.values a.1 = X.enc a.2) ∧
  ∃ ρ : Fin L → F,
    v.ops = (X.indices o).map (fun j => (v.values j, ρ j)) ∧
    List.Forall₂ (Opens X.pg) (X.commitments o)
      ((X.indices o).map fun j => (v.values j, ρ j)) ∧
    ∀ p, let ids := X.selectedCoordinates o p
         let ops := ids.map fun j => (v.values j, ρ j)
         let s := X.statement p o
         ids.length = (X.wire p o).length ∧
         (∀ j ∈ ids, j ∈ X.indices o) ∧
         (X.meaning p).iss s (ids.map v.values) ∧
         ∃ w, r p = .inl (ops,w) ∧
           List.Forall₂ (Opens X.pg) ((X.meaning p).commits s) ops ∧
           (X.meaning p).rel s ops w

theorem joint_of_aligned (k : I.Key) (o : Out) (v : Vector F L I.Auth) (r : X.Results)
    (bound : X.BoundTo k o) (wired : X.Wired o) (uniq : (X.indices o).Nodup)
    (core : X.CoreHolds k o (.inl v)) (agree : X.Aligned o v r)
    (domains : X.Domains o v.values) : X.JointWitness k o v r := by
  obtain ⟨auth, disc, ρ, ops, opened, modules⟩ :=
    X.sharedCoordinates k o v r bound wired uniq core agree
  refine ⟨auth, disc, ρ, ops, opened, ?_⟩
  intro p
  obtain ⟨len, mem, w, actual, opens, rel⟩ := modules p
  exact ⟨len, mem, domains p, w, actual, opens, rel (domains p)⟩

/-- A direct promise about the domain of authenticated values suffices
without log access. This premise is trivial for unguarded relations. -/
theorem indexedConditional (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (bound : X.BoundTo k o) (wired : X.Wired o) (uniq : (X.indices o).Nodup)
    (hc : X.CoreHolds k o e) (hp : X.PluginsHold o r)
    (domain : ∀ v, e = .inl v → I.verifies k (I.domain (I.pk k)) v.values v.witness →
      X.Domains o v.values) :
    (∃ v, e = .inl v ∧ X.JointWitness k o v r) ∨ X.Alternative k o e r := by
  rcases X.conditional k o e r bound wired hc hp with ⟨v,hv,core,auth,agree⟩ | alt
  · exact Or.inl ⟨v,hv,X.joint_of_aligned k o v r bound wired uniq core agree (domain v hv auth)⟩
  · exact Or.inr alt

/-- With issuance promises only for admitted records, first obtain a
record from the successful log. All modules then use that same record.
Only disclosed messages need to agree as raw values. -/
theorem indexedAttribution (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (log : List (Fin L → Msg)) (logged : ∀ M ∈ log, X.admits M)
    (link : ∀ M, X.admits M → X.Linked M o)
    (bound : X.BoundTo k o) (wired : X.Wired o) (uniq : (X.indices o).Nodup)
    (hc : X.CoreHolds k o e) (hp : X.PluginsHold o r) :
    (∃ v M, e = .inl v ∧ X.scan log v.values = some M ∧ M ∈ log ∧ X.admits M ∧
      v.values = X.enc ∘ M ∧ (∀ a ∈ X.disclosed o, M a.1 = a.2) ∧ X.JointWitness k o v r) ∨
    X.Forgery k log e ∨ X.Collision o log ∨ X.Alternative k o e r := by
  rcases X.attribution k o e r log logged link bound wired hc hp with ret | other
  · obtain ⟨v, M, hv, scan, mem, adm, sat, u, hu, _, eq, _, agree, _⟩ := ret
    have h : v = u := Sum.inl.inj (hv.symm.trans hu)
    subst u
    subst e
    refine Or.inl ⟨v, M, rfl, scan, mem, adm, eq, sat.1, ?_⟩
    apply X.joint_of_aligned k o v r bound wired uniq hc agree
    rw [eq, domains_iff_linked]
    exact link M adm
  · exact Or.inr other

end Socket.Credential.Frame

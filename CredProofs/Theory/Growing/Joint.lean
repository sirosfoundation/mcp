import CredProofs.Theory.Growing.Presentation

/-! Uniform-role projection for the actual early issuance experiment.
Only the reduction samples a replacement state. The original, extraction
experiment and signing client use the real, capped issuer. -/
namespace CredProofs.Theory.Growing
open Model Model.Installation Primitives OracleComp
open CredProofs.Theory.Composition
noncomputable section

structure Issue (d : Series) where
  service : ∀ n, Early (d n).s
  T : Nat → Type
  cap : Nat → Nat
  wallet : ∀ n, (service n).Wallet (T n) (cap n)

variable {d : Series}
namespace Issue
variable (i : Issue d)

abbrev keys : Keys d := fun n => (i.service n).key
abbrev States := ∀ n, Seed ((i.service n).Tape (i.T n))
abbrev Readers := ∀ n, (i.service n).Extract (i.T n)
abbrev Forgeries := ∀ n, Early.Forger (c:=(d n).c) (I:=(d n).I)
  (L:=(d n).L) (a:=(d n).a) (i.T n) (i.cap n)

def cases (v : i.States) : Points d := fun n =>
  ⟨i.keys n, (i.service n).Tape (i.T n), (i.service n).marginal (i.wallet n),
    (v n).law, (i.service n).writer (i.wallet n)⟩

def output (v : i.States) (e : Growing.Readers (i.cases v)) : i.Readers :=
  fun n => (i.cases v n).extraction (e n)

def client (e : i.Readers) : i.Forgeries :=
  fun n => (i.service n).forward (i.wallet n) (e n)

/-- This condition includes implementing the simulated bit reader on a
real tape with only the issuer descriptor, wallet return and fresh nonce. -/
def closes (v : i.States) (h : Codes (i.cases v)) (a : Policy d i.keys)
    (ok : i.Readers → Prop) (permitted : i.Forgeries → Prop) :=
  eligible (i.cases v) h a fun e =>
    ok (i.output v e) ∧ permitted (i.client (i.output v e))

def unforgeable (permitted : i.Forgeries → Prop) :=
  ∀ b, permitted b → Small fun n => (i.service n).forge (b n)

def attained (ok : i.Readers → Prop) (permitted : i.Forgeries → Prop) :=
  ∃ e, ok e ∧ permitted (i.client e) ∧
    (∀ n, (fun z => (z.1,z.2.1,z.2.2.1)) <$> (i.service n).run (i.wallet n) (e n)
        =ᵈ (do return (← (d n).s.setup, ← (i.service n).earlyRun (i.wallet n)))) ∧
    (Small fun n => (i.service n).miss (i.wallet n) (e n)) ∧
    (Small fun n => (i.service n).unsupported (i.wallet n))

theorem recovery (v : i.States) (h : Codes (i.cases v)) (a : Policy d i.keys)
    (ok : i.Readers → Prop) (permitted : i.Forgeries → Prop)
    (poly : Polynomial fun n => (d n).f.count+1)
    (pub : ∀ n, (i.service n).publicVectors)
    (close : i.closes v h a ok permitted)
    (proofs : a.localKnowledge) (binding : a.secure)
    (sample : Small (sampling (i.cases v) h)) (state : Small (adjustment (i.cases v)))
    (signer : i.unforgeable permitted) : i.attained ok permitted := by
  obtain ⟨e, ⟨adm, allowed⟩, good⟩ := recover (i.cases v) h a _ poly close proofs
    binding sample state
  let r := i.output v e
  have miss : Small fun n => (i.service n).miss (i.wallet n) (r n) :=
    (good.add (signer (i.client r) allowed)).mono fun n =>
      Issuance.miss_le_opening_error_add_forgery (i.service n) (i.wallet n) (r n)
  exact ⟨r,adm,allowed,fun n => Issuance.retained_law (i.service n) (i.wallet n) (r n),
    miss,miss.mono fun n =>
      Issuance.unsupported_le_miss (i.service n) (i.wallet n) (r n) (pub n)⟩

end Issue

/-- The two uses of local knowledge and binding share the very same
program classes. Their operational closures and sampler costs are explicit. -/
theorem presentationAndIssuance (i : Issue d) (v : i.States) (h : Codes (i.cases v))
    (q : Presentation d i.keys) (a : Policy d i.keys)
    (ok : i.Readers → Prop) (permitted : i.Forgeries → Prop)
    (b : ∀ n, Honest (d n))
    (poly : Polynomial fun n => (d n).f.count+1)
    (pub : ∀ n, (i.service n).publicVectors)
    (project : q.closes a) (close : i.closes v h a ok permitted)
    (proofs : a.localKnowledge) (binding : a.secure)
    (sample : Small (sampling (i.cases v) h)) (state : Small (adjustment (i.cases v)))
    (signer : i.unforgeable permitted) (sim : Small fun n => avg (b n).rates) :
    (∀ n, (d n).s.Reliable 0) ∧ q.knowledge ∧ Statistical b ∧ i.attained ok permitted :=
  ⟨(honest b poly sim).1, knowledge q a poly project proofs binding, (honest b poly sim).2,
    i.recovery v h a ok permitted poly pub close proofs binding sample state signer⟩

end
end CredProofs.Theory.Growing

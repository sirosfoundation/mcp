import CredProofs.Security.Concrete.SharpLinear
import CredProofs.Security.Concrete.KeyedDate

/-! App. D.A and E.C. Five signed attributes, disclosures 0 and 1, commitments 2 and 3. The second commitment feeds DATE. Both interval endpoints enter the request digest. -/
namespace CredProofs.Security.Concrete.RangeFrame
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}

abbrev Values := Fin 5 → Fr
abbrev Pair := Fin 2 → Fr
abbrev Row (G : Type) := G × Values
abbrev Response := Readers.Secrets Fr 5 2
abbrev Image (G : Type) := G × G × Pair × (Fin 2 → G)
abbrev Words := Fin 3 → Word
abbrev Body := SharpFrame.Body
abbrev Cache (A : Type) := Table A Word

structure Config (G N D : Type) (d : Nat) where
  U : G
  H : G
  B : G
  Y : Fin 5 → G
  g : G
  h : G
  lo : Nat
  hi : Nat
  hash : G → N → Nat → Nat → Pair → (Fin 2 → G) → D

structure Header (G N D : Type) where
  issuer : G
  nonce : N
  digest : D
  disclosed : Pair
  commitments : Fin 2 → G

structure Packet (G N D : Type) (d : Nat) where
  header : Header G N D
  body : Body G
  holder : Fr × Fr
  validity : Fr × Response
  date : Date.Transcript Fr G d

inductive Query (G N D : Type) (d : Nat)
  | holder (f : Header G N D) (v : Body G) (a : G)
  | validity (f : Header G N D) (v : Body G) (a : Image G)
  | date (q : G × D × N × Nat × Nat × G ×
    (Fin (d+1) → G) × (Fin (d+1) → G) × (Fin (d+1) → G))

def disclose (m : Values) : Pair := fun i => m (![0,1] i)
def pos : Fin 2 → Fin 5 := ![2,3]

variable (s : Config G N D d)

def numerator (P : G) (m : Values) : G := s.B + P + ∑ j, m j • s.Y j

def issue [DecidableEq G] (x : Fr) (l : Row G) : Law (Option (G × Fr)) := do
  let e ← draw Fr
  let z := numerator s l.1 l.2
  if z = 0 ∨ x+e = 0 then return none
  return some ((x+e)⁻¹ • z,e)

def commits (m : Values) (ρ : Pair) : Fin 2 → G :=
  fun i => m (pos i) • s.g + ρ i • s.h

def allowed (m : Values) := s.lo ≤ (m 3).val ∧ (m 3).val ≤ s.hi

def Valid : Prop :=
  s.lo < s.hi ∧ s.hi < 2^32 ∧ d+1 = Nat.size (s.hi-s.lo) ∧
  (Date.weights d (s.hi-s.lo) (Fin.last d) : Fr) ≠ 0

def header (issuer : G) (n : N) (disc : Pair) (C : Fin 2 → G) : Header G N D :=
  ⟨issuer,n,s.hash issuer n s.lo s.hi disc C,disc,C⟩
def representation (v : Body G) : Response →ₗ[Fr] Image G where
  toFun w :=
    let m := w.2.2.2.2.1
    (-w.1 • v.a + w.2.1 • v.d,
      w.2.2.1 • v.d - (∑ j, m j • s.Y j) + w.2.2.2.1 • s.H,
      disclose m,commits s m w.2.2.2.2.2)
  map_add' u w := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.fst_add,Prod.snd_add,neg_add,add_smul]
      abel
    · simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
      abel
    · rfl
    · funext i
      simp only [Prod.fst_add,Prod.snd_add,commits,Pi.add_apply,add_smul]
      abel
  map_smul' t w := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_neg,mul_smul,smul_add,
        RingHom.id_apply]
    · simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_smul,
        smul_add,smul_sub,Finset.smul_sum,RingHom.id_apply]
    · rfl
    · funext i
      simp only [Prod.smul_fst,Prod.smul_snd,commits,Pi.smul_apply,
        smul_eq_mul,mul_smul,smul_add,RingHom.id_apply]

def target (f : Header G N D) (v : Body G) : Image G :=
  (v.b,s.B + v.blinded,f.disclosed,f.commitments)

def first (p : Packet G N D d) :=
  representation s p.body p.validity.2 - p.validity.1 • target s p.header p.body


def address (p : Packet G N D d) : Fin 3 → Query G N D d :=
  ![.holder p.header p.body (Keyed.holderFirst s.H p.body.blinded p.holder.1 p.holder.2),
    .validity p.header p.body (first s p),
    .date (Date.payload p.header.issuer p.header.digest p.header.nonce s.lo s.hi
      (p.header.commitments 1) s.g s.h p.date)]

open Schemes.Readers
theorem holder (p q : Packet G N D d)
    (same : address s p 0 = address s q 0) (ne : p.holder.1 ≠ q.holder.1) :
    (diff p.holder q.holder) • s.H = p.body.blinded := by
  change Query.holder (d:=d) p.header p.body (Keyed.holderFirst s.H p.body.blinded p.holder.1 p.holder.2) =
    Query.holder (d:=d) q.header q.body (Keyed.holderFirst s.H q.body.blinded q.holder.1 q.holder.2) at same
  obtain ⟨_,body,ha⟩ := Query.holder.inj same
  rw [← body] at ha
  exact Representation.linear (LinearMap.toSpanSingleton Fr G s.H) p.body.blinded p.holder q.holder ha ne

theorem validity (p q : Packet G N D d)
    (same : address s p 1 = address s q 1) (ne : p.validity.1 ≠ q.validity.1) :
    representation s p.body (diff p.validity q.validity) = target s p.header p.body := by
  change Query.validity (d:=d) p.header p.body (first s p) =
    Query.validity (d:=d) q.header q.body (first s q) at same
  obtain ⟨hdr,body,ha⟩ := Query.validity.inj same
  unfold first at ha
  rw [← body,← hdr] at ha
  exact Representation.linear _ _ _ _ ha ne

end

end CredProofs.Security.Concrete.RangeFrame

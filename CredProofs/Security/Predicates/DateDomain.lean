import CredProofs.Lemmas.DateDomain
import CredProofs.Security.Predicates.Interval
import CredProofs.Security.Predicates.Digits
import CredProofs.Primitives.Commitment

/-! P2.2. A public challenge function is an independently drawn parameter.
No property of a hash function or availability of a second response is implicit.
Only the single original transcript goes in the submitted proof. -/
namespace CredProofs.DateDomain
open Schemes Security.Predicates Primitives
noncomputable section

variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

/-- Joint public base draw and the commitment blinding law. -/
structure Bases (r : ℕ) (G : Type) where
  setup : Law (G × G)
  fresh : Law (ZMod r)

def ped (u : G × G) (m s : ZMod r) := m • u.1 + s • u.2

abbrev com (b : Bases r G) : Commitment where
  Message := ZMod r
  Word := G
  Coin := ZMod r
  Parameter := G × G
  setup := b.setup
  fresh := b.fresh
  commit := ped

theorem difference (u : G × G) (a b s t : ZMod r) :
    ped u b t - ped u a s = ped u (b-a) (t-s) := by
  simp only [ped,sub_smul,sub_add_sub_comm]

/-- Public typed payload. A nonce, both commitments, both generators,
the interval, the checked point and the reconstructed first message. -/
abbrev Address (G : Type) (n : ℕ) := (G × G) × (Fin 2 → G) × ℕ × ℕ × ℕ × G ×
    (Fin (n+1) → G) × (Fin (n+1) → G) × (Fin (n+1) → G)

structure Window (r : ℕ) (G : Type) where
  hi : ℕ
  n : ℕ
  pos : 0 < hi
  small : hi < 2^32
  fits : hi < r
  size : n + 1 = Nat.size hi
  setup : Law (Address G n → ZMod r)
  coins : Law ((Fin n → ZMod r) × Date.Responses (ZMod r) n)

namespace Window
variable (w : Window r G)

abbrev Seed := Address G w.n → ZMod r
abbrev Tape := (Fin w.n → ZMod r) × Date.Responses (ZMod r) w.n
abbrev Proof := Date.Transcript (ZMod r) G w.n

omit [AddCommGroup G] [Module (ZMod r) G] in
theorem nonzero : (Date.weights w.n (w.hi-0) (Fin.last w.n) : ZMod r) ≠ 0 := by
  have lo := (Weights.limit w.size).1
  have pow : 0 < 2^w.n := Nat.two_pow_pos _
  have fit := w.fits
  simp only [Date.weights,Fin.snoc_last,Nat.sub_zero]
  intro eq
  have h := congrArg ZMod.val eq
  rw [ZMod.val_cast_of_lt (by omega),ZMod.val_zero] at h
  omega

def word (k : w.Seed) (u : G × G) (C : Fin 2 → G) (nonce : ℕ) (point : G) (p : w.Proof) :=
  k (Date.payload u C nonce 0 w.hi point u.1 u.2 p)

def check (k : w.Seed) (u : G × G) (C : Fin 2 → G) (nonce : ℕ) (point : G)
    (p : w.Proof) :=
  Date.accepts 0 w.hi point u.1 id (w.word k u C nonce point p) p

def play (u : G × G) (m s : ZMod r) (t : w.Tape) :=
  Date.make u.1 u.2 0 w.hi m.val s t.1 t.2

def send (k : w.Seed) (u : G × G) (C : Fin 2 → G) (nonce : ℕ) (point : G)
    (m s : ZMod r) (t : w.Tape) : w.Proof :=
  w.play u m s t (w.word k u C nonce point (w.play u m s t 0))

theorem responds (u : G × G) (m s : ZMod r) (t : w.Tape) (short : m.val ≤ w.hi)
    (c : ZMod r) :
    Date.accepts 0 w.hi (ped u m s) u.1 id c (w.play u m s t c) ∧
    Date.first u.1 u.2 (w.play u m s t c) = Date.first u.1 u.2 (w.play u m s t 0) := by
  have h := Interval.verify id c 0 w.hi m.val u.1 u.2 s t.1 t.2 w.pos w.small
    (Nat.zero_le _) short (by rw [Nat.sub_zero]; exact w.size) w.nonzero
  rw [ZMod.natCast_zmod_val] at h
  exact h

theorem accepts (k : w.Seed) (u : G × G) (C : Fin 2 → G) (nonce : ℕ) (point : G)
    (m s : ZMod r) (t : w.Tape) (opening : point = ped u m s) (short : m.val ≤ w.hi) :
    w.check k u C nonce point (w.send k u C nonce point m s t) := by
  subst point
  let c := w.word k u C nonce (ped u m s) (w.play u m s t 0)
  obtain ⟨yes,eq⟩ := w.responds u m s t short c
  change Date.accepts 0 w.hi (ped u m s) u.1 id
    (k (u,C,nonce,0,w.hi,ped u m s,Date.first u.1 u.2 (w.play u m s t c))) (w.play u m s t c)
  rw [eq]
  exact yes

theorem comparison (k : w.Seed) (u : G × G) (C : Fin 2 → G) (nonce : ℕ)
    (a b s t : ZMod r) (mask : w.Tape) (last : b.val ≤ w.hi) (order : a.val ≤ b.val) :
    let point := ped u b t - ped u a s
    w.check k u C nonce point (w.send k u C nonce point (b-a) (t-s) mask) :=
  w.accepts _ _ _ _ _ _ _ _ (difference u a b s t) (complete last order)

/-- The partner is reader evidence. It need not verify under the original
challenge function. It must pass the native two-response compatibility test. -/
def compatible (u : G × G) (point : G) (p q : w.Proof) :=
  Date.compatible 0 w.hi point u.1 u.2 p q

def read (p q : w.Proof) := Date.read 0 w.hi p q

theorem extracted (u : G × G) (point : G) (p q : w.Proof) (h : w.compatible u point p q) :
    Date.explains u.1 u.2 point 0 w.hi (w.read p q) :=
  Digits.read 0 w.hi point u.1 u.2 p q h

/-- A holder who knows the opening and tape can answer a second scalar.
This is a completeness check. It is not a replay assumption for other writers. -/
theorem honest_pair (k : w.Seed) (u : G × G) (C : Fin 2 → G) (nonce : ℕ)
    (m s : ZMod r) (t : w.Tape) (short : m.val ≤ w.hi) :
    let p := w.send k u C nonce (ped u m s) m s t
    w.compatible u (ped u m s) p (w.play u m s t (p.1+1)) := by
  let c := w.word k u C nonce (ped u m s) (w.play u m s t 0)
  obtain ⟨a,x⟩ := w.responds u m s t short c
  obtain ⟨b,y⟩ := w.responds u m s t short (c+1)
  exact ⟨a.1,b.1,x.trans y.symm,show c ≠ c + 1 from fun eq => one_ne_zero (add_left_cancel
    ((Eq.symm eq).trans (add_zero c).symm))⟩

end Window
end
end CredProofs.DateDomain

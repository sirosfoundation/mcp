; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; A generic Z_r-module, r the order of BLS12-381's G1 (the scalar field of A.2.4, "Operations
; on scalars of Z_r ... are performed in the finite field modulo r"), with the algebra the
; completeness and extraction proofs (CD-9, CD-10) need.
;
; The module is an encapsulate (m-p, m-id, m-add, m-neg, m-smul) whose constraints are those
; of G-1 (curve/model.lisp) for G1, written with total functions:
;   closure (unconditional):  m-p-of-m-id, m-p-of-m-add, m-p-of-m-neg, m-p-of-m-smul;
;   m-p is boolean:           m-p-booleanp;
;   scalars are read mod r:   m-smul-of-mod-r      (P * s = P * (ifix(s) mod r), unconditional);
;   abelian group:            m-add-assoc, m-add-comm, m-add-id-right, m-add-neg-right;
;   module laws:              m-smul-add-points    ((P + Q) * s = P * s + Q * s),
;                             m-smul-add-scalars   (P * (a + b) = P * a + P * b),
;                             m-smul-smul          ((P * a) * b = P * (a b)),
;                             m-smul-one           (P * 1 = P);
;   prime order:              m-prime-order        (P != 0, P * s = 0  ==>  s = 0 mod r).
; The point is the first argument of m-smul, as the text writes P * s. The witness is Z_r.
;
; Every theorem below is proved from these constraints only, so it holds for every model of
; them; def-module-theory (module-transfer.lisp) restates it for another set of function
; symbols (the model's G1) by functional instantiation. The theorems that def-module-theory
; transfers are introduced with def-m-lemma, which records them in the table
; m-transfer-lemmas.
;
; Contents:
;  - the constraints (above);
;  - group consequences: m-add-id-left, m-add-neg-left, m-add-comm-2, m-add-neg-cancel-left,
;    m-add-neg-cancel-right, m-add-cancel-left, m-add-cancel-right, m-add-equal-self,
;    m-add-equal-id, m-neg-neg, m-neg-id, m-neg-add, m-neg-unique;
;  - scalar multiplication: m-smul-zero, m-smul-of-m-id, m-smul-ifix, m-smul-mod,
;    m-smul-of-mod-ifix, m-smul-mod-equal (congruence), m-smul-negative-scalar,
;    m-smul-of-m-neg, m-smul-minus-one, m-neg-as-smul (disabled), m-smul-equal-id,
;    m-smul-injective-point (P |-> P * d is injective for d != 0 mod r),
;    m-smul-injective-scalar;
;  - the scalar inverse zr-inv (Kestrel's pfield::inv on s mod r, the function of
;    mm-inverse, mm/group.lisp): natp-of-zr-inv, zr-inv-bound, zr-inv-correct,
;    zr-inv-correct-commuted, zr-inv-nonzero, zr-inv-unique (any i with s i = 1 mod r is
;    zr-inv(s) mod r), zr-inv-of-mod, zr-inv-is-fermat ((s^(r-2)) mod r = zr-inv(s));
;  - inverse on points: m-smul-smul-inverse ((P * d) * i = P when d i = 1 mod r),
;    m-smul-smul-zr-inv, m-smul-zr-inv-smul, m-smul-of-product-with-zr-inv,
;    m-solve-smul (P * d = Q  ==>  P = Q * d^-1);
;  - equations: m-equal-iff-difference (disabled), m-equal-by-lincomb (the
;    linear-combination step: X = Y follows from U = V when X - Y = (U - V) * k);
;  - theory m-algebra-rules: the module rewrite rules (constraints and consequences).
; The books built on this one: module-normalize.lisp (the normalizer: a meta rule for module
; identities), module-dot.lisp (dot, A.2.2), module-transfer.lisp (def-module-theory,
; defthm-m-lincomb).

(in-package "ETSI-CD")

(include-book "kestrel/prime-fields/inv" :dir :system)
(include-book "kestrel/crypto/primes/bls12-381-prime" :dir :system)
(local (include-book "arithmetic-5/top" :dir :system))

;; r, the order of G1 (A.2.5); the value of *mm-r* (mm/hash.lisp).
(defconst *m-r* #x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001)

;; r is prime: Kestrel's Pratt certificate (kestrel/crypto/primes/bls12-381-prime).
(defthm m-primep-r
  (dm::primep *m-r*)
  :hints (("Goal" :use primes::primep-of-bls12-381-scalar-field-prime-constant)))

;; ---------------------------------------------------------------------------------------------
;; Recording the theorems to transfer

;; (def-m-lemma NAME FORMULA [:hints H] [:rule-classes RC] [:disabled t]) is defthm, and
;; records (FORMULA RC DISABLED) under NAME in the table m-transfer-lemmas.
(defmacro def-m-lemma (name formula &key hints (rule-classes ':rewrite) disabled)
  `(progn
     (defthm ,name ,formula
       ,@(and hints `(:hints ,hints))
       :rule-classes ,rule-classes)
     ,@(and disabled `((in-theory (disable ,name))))
     (table m-transfer-lemmas ',name '(,formula ,rule-classes ,disabled))))

;; (def-m-fn NAME FORMALS BODY) is defun, for a function whose body calls the module
;; operations (so an instance needs its own copy); it records (FORMALS BODY) under NAME in the
;; table m-transfer-functions.
(defmacro def-m-fn (name formals body)
  `(progn
     (defun ,name ,formals ,body)
     (table m-transfer-functions ',name '(,formals ,body))))

;; ---------------------------------------------------------------------------------------------
;; The module

(encapsulate
  (((m-p *) => *)
   ((m-id) => *)
   ((m-add * *) => *)
   ((m-neg *) => *)
   ((m-smul * *) => *))

  ;; Witness: Z_r, points are the naturals below r.
  (local (defun m-p (x) (and (natp x) (< x *m-r*))))
  (local (defun m-id () 0))
  (local (defun m-add (p q) (mod (+ (ifix p) (ifix q)) *m-r*)))
  (local (defun m-neg (p) (mod (- (ifix p)) *m-r*)))
  (local (defun m-smul (p s) (mod (* (ifix p) (ifix s)) *m-r*)))

  (defthm m-p-booleanp
    (booleanp (m-p x))
    :rule-classes :type-prescription)

  (defthm m-p-of-m-id
    (m-p (m-id)))

  (defthm m-p-of-m-add
    (m-p (m-add p q)))

  (defthm m-p-of-m-neg
    (m-p (m-neg p)))

  (defthm m-p-of-m-smul
    (m-p (m-smul p s)))

  ;; As a rewrite rule this would loop; m-smul-of-mod-ifix and m-smul-mod (below) are the
  ;; rewrite rules.
  (defthm m-smul-of-mod-r
    (equal (m-smul p s)
           (m-smul p (mod (ifix s) *m-r*)))
    :rule-classes nil)

  (defthm m-add-assoc
    (implies (and (m-p p) (m-p q) (m-p z))
             (equal (m-add (m-add p q) z)
                    (m-add p (m-add q z)))))

  (defthm m-add-comm
    (implies (and (m-p p) (m-p q))
             (equal (m-add p q)
                    (m-add q p))))

  (defthm m-add-id-right
    (implies (m-p p)
             (equal (m-add p (m-id))
                    p)))

  (defthm m-add-neg-right
    (implies (m-p p)
             (equal (m-add p (m-neg p))
                    (m-id))))

  (defthm m-smul-add-points
    (implies (and (m-p p) (m-p q) (integerp s))
             (equal (m-smul (m-add p q) s)
                    (m-add (m-smul p s) (m-smul q s)))))

  (defthm m-smul-add-scalars
    (implies (and (m-p p) (integerp a) (integerp b))
             (equal (m-smul p (+ a b))
                    (m-add (m-smul p a) (m-smul p b)))))

  (defthm m-smul-smul
    (implies (and (m-p p) (integerp a) (integerp b))
             (equal (m-smul (m-smul p a) b)
                    (m-smul p (* a b)))))

  (defthm m-smul-one
    (implies (m-p p)
             (equal (m-smul p 1)
                    p)))

  (defthm m-prime-order
    (implies (and (m-p p)
                  (not (equal p (m-id)))
                  (integerp s)
                  (equal (m-smul p s) (m-id)))
             (equal (mod s *m-r*) 0))
    :rule-classes nil
    :hints (("Goal" :use ((:instance pfield::equal-of-0-and-mul-gen
                                     (pfield::x p) (pfield::y s) (pfield::p *m-r*))
                          m-primep-r)
             :in-theory (e/d (pfield::mul) (pfield::equal-of-0-and-mul-gen m-primep-r
                                                                            (:e dm::primep)))))))

;; ---------------------------------------------------------------------------------------------
;; Group consequences

(def-m-lemma m-add-id-left
  (implies (m-p p)
           (equal (m-add (m-id) p)
                  p))
  :hints (("Goal" :use (:instance m-add-comm (p (m-id)) (q p))
           :in-theory (disable m-add-comm))))

(def-m-lemma m-add-neg-left
  (implies (m-p p)
           (equal (m-add (m-neg p) p)
                  (m-id)))
  :hints (("Goal" :use (:instance m-add-comm (p (m-neg p)) (q p))
           :in-theory (disable m-add-comm))))

;; Commutativity inside a right-associated sum.
(def-m-lemma m-add-comm-2
  (implies (and (m-p p) (m-p q) (m-p z))
           (equal (m-add p (m-add q z))
                  (m-add q (m-add p z))))
  :rule-classes ((:rewrite :loop-stopper ((p q m-add))))
  :hints (("Goal" :use ((:instance m-add-assoc (p p) (q q) (z z))
                        (:instance m-add-assoc (p q) (q p) (z z))
                        (:instance m-add-comm (p p) (q q)))
           :in-theory (disable m-add-assoc m-add-comm))))

(def-m-lemma m-add-neg-cancel-left
  (implies (and (m-p p) (m-p q))
           (equal (m-add (m-neg p) (m-add p q))
                  q))
  :hints (("Goal" :use (:instance m-add-assoc (p (m-neg p)) (q p) (z q))
           :in-theory (disable m-add-assoc m-add-comm))))

(def-m-lemma m-add-neg-cancel-right
  (implies (and (m-p p) (m-p q))
           (equal (m-add p (m-add (m-neg p) q))
                  q))
  :hints (("Goal" :use (:instance m-add-assoc (p p) (q (m-neg p)) (z q))
           :in-theory (disable m-add-assoc m-add-comm))))

;; Cancellation: P + Q = P + Z  <==>  Q = Z.
(def-m-lemma m-add-cancel-left
  (implies (and (m-p p) (m-p q) (m-p z))
           (equal (equal (m-add p q) (m-add p z))
                  (equal q z)))
  :hints (("Goal" :use ((:instance m-add-neg-cancel-left (p p) (q q))
                        (:instance m-add-neg-cancel-left (p p) (q z)))
           :in-theory (disable m-add-neg-cancel-left m-add-comm m-add-comm-2))))

(def-m-lemma m-add-cancel-right
  (implies (and (m-p p) (m-p q) (m-p z))
           (equal (equal (m-add q p) (m-add z p))
                  (equal q z)))
  :hints (("Goal" :use ((:instance m-add-cancel-left (p p) (q q) (z z))
                        (:instance m-add-comm (p q) (q p))
                        (:instance m-add-comm (p z) (q p)))
           :in-theory (disable m-add-cancel-left m-add-comm m-add-comm-2))))

;; P + Q = P  <==>  Q = 0.
(def-m-lemma m-add-equal-self
  (implies (and (m-p p) (m-p q))
           (equal (equal (m-add p q) p)
                  (equal q (m-id))))
  :hints (("Goal" :use (:instance m-add-cancel-left (p p) (q q) (z (m-id)))
           :in-theory (disable m-add-cancel-left m-add-comm m-add-comm-2))))

;; P + Q = 0  <==>  Q = -P.
(def-m-lemma m-add-equal-id
  (implies (and (m-p p) (m-p q))
           (equal (equal (m-add p q) (m-id))
                  (equal q (m-neg p))))
  :hints (("Goal" :use (:instance m-add-cancel-left (p p) (q q) (z (m-neg p)))
           :in-theory (disable m-add-cancel-left m-add-comm m-add-comm-2))))

(def-m-lemma m-neg-unique
  (implies (and (m-p p) (m-p q) (equal (m-add p q) (m-id)))
           (equal (m-neg p) q))
  :rule-classes nil
  :hints (("Goal" :use m-add-equal-id
           :in-theory (disable m-add-equal-id))))

(def-m-lemma m-neg-neg
  (implies (m-p p)
           (equal (m-neg (m-neg p))
                  p))
  :hints (("Goal" :use ((:instance m-neg-unique (p (m-neg p)) (q p))
                        m-add-neg-left)
           :in-theory (disable m-add-neg-left m-add-comm m-add-equal-id))))

(def-m-lemma m-neg-id
  (equal (m-neg (m-id))
         (m-id))
  :hints (("Goal" :use (:instance m-neg-unique (p (m-id)) (q (m-id)))
           :in-theory (disable m-add-equal-id))))

(def-m-lemma m-neg-add
  (implies (and (m-p p) (m-p q))
           (equal (m-neg (m-add p q))
                  (m-add (m-neg p) (m-neg q))))
  :hints (("Goal" :use ((:instance m-neg-unique (p (m-add p q))
                                   (q (m-add (m-neg p) (m-neg q))))
                        (:instance m-add-assoc (p p) (q q) (z (m-add (m-neg p) (m-neg q))))
                        (:instance m-add-comm-2 (p q) (q (m-neg p)) (z (m-neg q))))
           :in-theory (disable m-add-equal-id m-add-assoc m-add-comm m-add-comm-2))))

;; ---------------------------------------------------------------------------------------------
;; Scalar multiplication

(def-m-lemma m-smul-zero
  (implies (m-p p)
           (equal (m-smul p 0)
                  (m-id)))
  :hints (("Goal" :use ((:instance m-smul-add-scalars (p p) (a 0) (b 0))
                        (:instance m-add-equal-self (p (m-smul p 0)) (q (m-smul p 0))))
           :in-theory (disable m-smul-add-scalars m-add-equal-self))))

;; The reverse of m-smul-of-mod-r, a rewrite rule.
(def-m-lemma m-smul-of-mod-ifix
  (equal (m-smul p (mod (ifix s) *m-r*))
         (m-smul p s))
  :hints (("Goal" :use m-smul-of-mod-r)))

(def-m-lemma m-smul-ifix
  (equal (m-smul p (ifix s))
         (m-smul p s))
  :hints (("Goal" :use (m-smul-of-mod-r
                        (:instance m-smul-of-mod-r (s (ifix s))))
           :in-theory (disable m-smul-of-mod-ifix))))

(def-m-lemma m-smul-mod
  (implies (integerp s)
           (equal (m-smul p (mod s *m-r*))
                  (m-smul p s)))
  :hints (("Goal" :use m-smul-of-mod-r
           :in-theory (disable m-smul-of-mod-ifix))))

;; Scalars congruent mod r give the same multiple.
(def-m-lemma m-smul-mod-equal
  (implies (equal (mod (ifix a) *m-r*) (mod (ifix b) *m-r*))
           (equal (m-smul p a) (m-smul p b)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance m-smul-of-mod-r (s a))
                        (:instance m-smul-of-mod-r (s b)))
           :in-theory (disable m-smul-of-mod-ifix))))

(local
 (defthm m-smul-of-m-id-integer
   (implies (integerp s)
            (equal (m-smul (m-id) s) (m-id)))
   :hints (("Goal" :use ((:instance m-smul-add-points (p (m-id)) (q (m-id)) (s s))
                         (:instance m-add-equal-self (p (m-smul (m-id) s))
                                    (q (m-smul (m-id) s))))
            :in-theory (disable m-smul-add-points m-add-equal-self)))))

(def-m-lemma m-smul-of-m-id
  (equal (m-smul (m-id) s)
         (m-id))
  :hints (("Goal" :use ((:instance m-smul-ifix (p (m-id)))
                        (:instance m-smul-of-m-id-integer (s (ifix s))))
           :in-theory (disable m-smul-ifix m-smul-of-m-id-integer))))

(def-m-lemma m-smul-negative-scalar
  (implies (and (m-p p) (integerp s))
           (equal (m-smul p (- s))
                  (m-neg (m-smul p s))))
  :hints (("Goal" :use ((:instance m-neg-unique (p (m-smul p s)) (q (m-smul p (- s))))
                        (:instance m-smul-add-scalars (p p) (a s) (b (- s))))
           :in-theory (disable m-smul-add-scalars m-add-equal-id))))

(def-m-lemma m-smul-of-m-neg
  (implies (and (m-p p) (integerp s))
           (equal (m-smul (m-neg p) s)
                  (m-neg (m-smul p s))))
  :hints (("Goal" :use ((:instance m-neg-unique (p (m-smul p s)) (q (m-smul (m-neg p) s)))
                        (:instance m-smul-add-points (p p) (q (m-neg p)) (s s)))
           :in-theory (disable m-smul-add-points m-add-equal-id))))

(def-m-lemma m-smul-minus-one
  (implies (m-p p)
           (equal (m-smul p -1)
                  (m-neg p)))
  :hints (("Goal" :use (:instance m-smul-negative-scalar (p p) (s 1))
           :in-theory (disable m-smul-negative-scalar))))

(def-m-lemma m-neg-as-smul
  (implies (m-p p)
           (equal (m-neg p)
                  (m-smul p -1)))
  :disabled t)

;; P * s = 0  <==>  P = 0 or s = 0 mod r.
(def-m-lemma m-smul-equal-id
  (implies (and (m-p p) (integerp s))
           (equal (equal (m-smul p s) (m-id))
                  (or (equal p (m-id))
                      (equal (mod s *m-r*) 0))))
  :hints (("Goal" :use (m-prime-order
                        (:instance m-smul-mod-equal (a s) (b 0)))
           :in-theory (disable m-smul-mod))))

;; P |-> P * d is injective for d != 0 mod r.
(def-m-lemma m-smul-injective-point
  (implies (and (m-p p) (m-p q) (integerp d)
                (not (equal (mod d *m-r*) 0)))
           (equal (equal (m-smul p d) (m-smul q d))
                  (equal p q)))
  :hints (("Goal" :use ((:instance m-smul-equal-id (p (m-add p (m-neg q))) (s d))
                        (:instance m-smul-add-points (p p) (q (m-neg q)) (s d))
                        (:instance m-add-equal-id (p (m-smul p d)) (q (m-neg (m-smul q d))))
                        (:instance m-add-equal-id (p p) (q (m-neg q)))
                        (:instance m-neg-neg (p p))
                        (:instance m-neg-neg (p q)))
           :in-theory (disable m-smul-equal-id m-smul-add-points m-add-equal-id))))

;; s |-> P * s is injective mod r for P != 0.
(def-m-lemma m-smul-injective-scalar
  (implies (and (m-p p) (not (equal p (m-id))) (integerp a) (integerp b))
           (equal (equal (m-smul p a) (m-smul p b))
                  (equal (mod a *m-r*) (mod b *m-r*))))
  :hints (("Goal" :use ((:instance m-smul-equal-id (p p) (s (- a b)))
                        (:instance m-smul-add-scalars (p p) (a a) (b (- b)))
                        (:instance m-add-equal-id (p (m-smul p a)) (q (m-neg (m-smul p b))))
                        (:instance m-smul-mod-equal (a a) (b b)))
           :in-theory (disable m-smul-equal-id m-smul-add-scalars m-add-equal-id
                               m-smul-mod))))

;; ---------------------------------------------------------------------------------------------
;; The scalar inverse

;; inverse(s) (A.2.7) on s mod r; inverse(0) = 0. The body of mm-inverse (mm/group.lisp).
(defund zr-inv (s)
  (pfield::inv (mod (ifix s) *m-r*) *m-r*))

(defthm natp-of-zr-inv
  (natp (zr-inv s))
  :rule-classes (:rewrite :type-prescription)
  :hints (("Goal" :in-theory (enable zr-inv))))

(defthm zr-inv-bound
  (< (zr-inv s) *m-r*)
  :rule-classes (:rewrite :linear)
  :hints (("Goal" :in-theory (enable zr-inv))))

(defthm zr-inv-correct
  (implies (and (integerp s)
                (not (equal (mod s *m-r*) 0)))
           (equal (mod (* s (zr-inv s)) *m-r*)
                  1))
  :hints (("Goal" :use ((:instance pfield::mul-of-inv-arg2
                                   (pfield::x (mod s *m-r*)) (pfield::p *m-r*))
                        m-primep-r)
           :in-theory (e/d (zr-inv pfield::mul)
                           (pfield::mul-of-inv-arg2 m-primep-r (:e dm::primep))))))

(defthm zr-inv-correct-commuted
  (implies (and (integerp s)
                (not (equal (mod s *m-r*) 0)))
           (equal (mod (* (zr-inv s) s) *m-r*)
                  1))
  :hints (("Goal" :use zr-inv-correct
           :in-theory (disable zr-inv-correct))))

(defthm zr-inv-nonzero
  (implies (and (integerp s)
                (not (equal (mod s *m-r*) 0)))
           (not (equal (mod (zr-inv s) *m-r*) 0)))
  :hints (("Goal" :use zr-inv-correct
           :in-theory (disable zr-inv-correct))))

(defthm zr-inv-of-mod
  (implies (integerp s)
           (equal (zr-inv (mod s *m-r*))
                  (zr-inv s)))
  :hints (("Goal" :in-theory (enable zr-inv))))

(local
 (defthm m-mod-times-mod
   (implies (and (integerp x) (integerp y))
            (equal (mod (* x (mod y *m-r*)) *m-r*)
                   (mod (* x y) *m-r*)))))

(local
 (defthm m-integerp-mod
   (implies (integerp s)
            (integerp (mod s *m-r*)))))

;; Any inverse is zr-inv mod r: a user-defined inverse I(s) with s I(s) = 1 mod r has
;; I(s) mod r = zr-inv(s), so P * I(s) = P * zr-inv(s) (m-smul-mod-equal).
(defthm zr-inv-unique
  (implies (and (integerp s)
                (integerp i)
                (equal (mod (* s i) *m-r*) 1))
           (equal (zr-inv s)
                  (mod i *m-r*)))
  :rule-classes nil
  ;; i = i (s zr-inv(s)) = (i s) zr-inv(s) = zr-inv(s)  (mod r); s = 0 mod r is impossible.
  :hints (("Goal" :use ((:instance zr-inv-correct)
                        (:instance m-mod-times-mod (x i) (y (* s (zr-inv s))))
                        (:instance m-mod-times-mod (x (zr-inv s)) (y (* s i)))
                        (:instance m-mod-times-mod (x i) (y s)))
           :in-theory (disable zr-inv-correct m-mod-times-mod))))

;; Fermat: the inverse is s^(r-2) mod r (also for s = 0 mod r, where both are 0). The
;; proof avoids the arithmetic library (its rules on expt meet the exponent r - 2).
(local
 (defthm zr-inv-as-pow
   (implies (and (integerp s)
                 (not (equal (mod s *m-r*) 0)))
            (equal (zr-inv s)
                   (pfield::pow (mod s *m-r*) (- *m-r* 2) *m-r*)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable zr-inv pfield::inv pfield::minus1 pfield::fep-fix
                                       pfield::fep)))))

(local (include-book "kestrel/arithmetic-light/mod-and-expt" :dir :system))

(defthm zr-inv-is-fermat
  (implies (integerp s)
           (equal (mod (expt s (- *m-r* 2)) *m-r*)
                  (zr-inv s)))
  :hints (("Goal" :cases ((equal (mod s *m-r*) 0)))
          ("Subgoal 2" :use (zr-inv-as-pow
                             (:instance pfield::pow-rewrite
                                        (pfield::a (mod s *m-r*))
                                        (pfield::b (- *m-r* 2))
                                        (pfield::p *m-r*))
                             (:instance acl2::mod-of-expt-of-mod
                                        (acl2::i (- *m-r* 2)) (acl2::x s) (acl2::y *m-r*)))
           :in-theory '(m-integerp-mod (:e binary-+) (:e <) (:e natp) (:e integerp)))
          ("Subgoal 1" :use ((:instance acl2::mod-of-expt-of-mod
                                        (acl2::i (- *m-r* 2)) (acl2::x s) (acl2::y *m-r*)))
           :in-theory '(zr-inv ifix pfield::inv-of-0 (:e expt) (:e mod) (:e binary-+)
                               (:e natp) (:e integerp)))))

;; ---------------------------------------------------------------------------------------------
;; The inverse on points

;; (P * d) * i = P when d i = 1 mod r: the form for any user-defined inverse i.
(def-m-lemma m-smul-smul-inverse
  (implies (and (m-p p) (integerp d) (integerp i)
                (equal (mod (* d i) *m-r*) 1))
           (equal (m-smul (m-smul p d) i)
                  p))
  :hints (("Goal" :use (:instance m-smul-mod-equal (a (* d i)) (b 1))
           :in-theory (disable m-smul-mod))))

(def-m-lemma m-smul-of-product-with-zr-inv
  (implies (and (m-p p) (integerp d)
                (not (equal (mod d *m-r*) 0)))
           (equal (m-smul p (* d (zr-inv d)))
                  p))
  :hints (("Goal" :use (:instance m-smul-mod-equal (a (* d (zr-inv d))) (b 1))
           :in-theory (disable m-smul-mod))))

(def-m-lemma m-smul-smul-zr-inv
  (implies (and (m-p p) (integerp d)
                (not (equal (mod d *m-r*) 0)))
           (equal (m-smul (m-smul p d) (zr-inv d))
                  p)))

(def-m-lemma m-smul-zr-inv-smul
  (implies (and (m-p p) (integerp d)
                (not (equal (mod d *m-r*) 0)))
           (equal (m-smul (m-smul p (zr-inv d)) d)
                  p))
  :hints (("Goal" :use (:instance m-smul-mod-equal (a (* (zr-inv d) d)) (b 1))
           :in-theory (disable m-smul-mod))))

;; Solving for a point: P * d = Q  ==>  P = Q * d^-1.
(def-m-lemma m-solve-smul
  (implies (and (m-p p) (integerp d)
                (not (equal (mod d *m-r*) 0))
                (equal (m-smul p d) q))
           (equal p (m-smul q (zr-inv d))))
  :rule-classes nil)

;; ---------------------------------------------------------------------------------------------
;; Equations

(def-m-lemma m-equal-iff-difference
  (implies (and (m-p x) (m-p y))
           (equal (equal x y)
                  (equal (m-add x (m-neg y)) (m-id))))
  :disabled t
  :hints (("Goal" :use ((:instance m-neg-neg (p x)) (:instance m-neg-neg (p y)))
           :in-theory (disable m-neg-neg))))

;; The linear-combination step: X = Y follows from a hypothesis U = V when
;; X - Y = (U - V) * k. The identity X - Y = (U - V) * k is a goal for the normalizer
;; (module-normalize.lisp), but only without U = V in the context (there ACL2 rewrites V to U
;; inside it); defthm-m-lincomb (module-transfer.lisp) arranges the two steps.
(def-m-lemma m-equal-by-lincomb
  (implies (and (m-p x) (m-p y) (m-p u) (m-p v) (integerp k)
                (equal u v)
                (equal (m-add x (m-neg y))
                       (m-smul (m-add u (m-neg v)) k)))
           (equal x y))
  :rule-classes nil
  :hints (("Goal" :use (:instance m-equal-iff-difference (x x) (y y)))))

;; ---------------------------------------------------------------------------------------------
;; Theories

;; The rewrite rules of the module (constraints and consequences above). The normalizer
;; (module-normalize.lisp) needs none of them: (disable m-algebra-rules) keeps module terms as
;; written, so that the normalizer sees them unchanged.
(defconst *m-algebra-constraint-rules*
  '(m-add-assoc m-add-comm m-add-id-right m-add-neg-right m-smul-add-points m-smul-add-scalars
    m-smul-smul m-smul-one))

(defconst *m-algebra-derived-rules*
  '(m-add-id-left m-add-neg-left m-add-comm-2 m-add-neg-cancel-left
    m-add-neg-cancel-right m-add-cancel-left m-add-cancel-right m-add-equal-self m-add-equal-id
    m-neg-neg m-neg-id m-neg-add m-smul-zero m-smul-of-mod-ifix m-smul-ifix m-smul-mod
    m-smul-of-m-id m-smul-negative-scalar m-smul-of-m-neg m-smul-minus-one m-smul-equal-id
    m-smul-injective-point m-smul-injective-scalar m-smul-smul-inverse
    m-smul-of-product-with-zr-inv m-smul-smul-zr-inv m-smul-zr-inv-smul))

(deftheory m-algebra-rules
  (append *m-algebra-constraint-rules* *m-algebra-derived-rules*))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; G-1: the one curve model of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A): G1, G2, GT, the pairing h (A.2.5), the constants Identity_G1,
; Identity_G2, Identity_GT, P1, BP2 (A.2.6), the operations P + Q, -P, P * s (A.2.7), the
; subgroup checks (A.2.8) and the point encodings of E1 and E2 (A.2.9). Every book of this
; package that handles points uses these functions (mm/, etsi/, cd7/); the other names some
; books use are aliases of them (mm/group.lisp, etsi/encoding.lisp, cd7/recompute.lisp).
;
; The model is abstract (encapsulate). Its constraints are the curve facts the proofs assume
; (G1 and G2 have prime order r, so every element other than the
; identity has order r; GT is an abelian group; the pairing is bilinear and nondegenerate)
; and the text's statements about the encodings and the subgroup checks; nothing about
; BLS12-381's equations. Every theorem about the model therefore holds for every
; interpretation that satisfies them, in particular for BLS12-381.
;
; Representation. Carriers and operations are total functions. A scalar is any value; the
; operations read it as an integer mod r ((mm-g1-mul p s) = (mm-g1-mul p (mod (ifix s) r))).
; An interpretation fixes arguments that are not points as it likes, but always returns a
; point. The laws hold for points (and integers where they name scalars).
;
; Constraints (each exported as a theorem named below, all disabled; the theory CURVE-LAWS
; holds the rewrite rules among them, for books that reason about the group algebra:
;   (in-theory (enable curve-laws)) ).
;
;  G1 (A.2.5: "G_1 ... prime-order subgroup of order r"; additive notation; (P x) is
;  (mm-g1p x)). Every element other than the identity has order r (the prime-order
;  constraint), and the group is cyclic (the extension below), so G1 is isomorphic to Z_r, as
;  BLS12-381's G1 is:
;   curve-g1p-booleanp            (booleanp (mm-g1p x))                      [type-prescription]
;   curve-g1p-of-identity         (mm-g1p (mm-g1-identity))
;   curve-g1p-of-p1               (mm-g1p (mm-g1-p1))                        [A.2.6]
;   curve-g1p-of-add              (mm-g1p (mm-g1-add p q))
;   curve-g1p-of-neg              (mm-g1p (mm-g1-neg p))
;   curve-g1p-of-mul              (mm-g1p (mm-g1-mul p s))
;   curve-g1-mul-mod              (mm-g1-mul p s) = (mm-g1-mul p (mod (ifix s) r))  [nil]
;   curve-g1-add-assoc            (P p) (P q) (P z) => (p + q) + z = p + (q + z)
;   curve-g1-add-comm             (P p) (P q)       => p + q = q + p
;   curve-g1-add-identity         (P p)             => p + Identity_G1 = p
;   curve-g1-add-neg              (P p)             => p + (-p) = Identity_G1
;   curve-g1-mul-add-point        (P p) (P q) (integerp s)         => (p + q) * s = p * s + q * s
;   curve-g1-mul-add-scalar       (P p) (integerp a) (integerp b)  => p * (a + b) = p * a + p * b
;   curve-g1-mul-mul              (P p) (integerp a) (integerp b)  => (p * a) * b = p * (a b)
;   curve-g1-mul-1                (P p)             => p * 1 = p
;   curve-g1-prime-order          (P p), p != Identity_G1, (integerp s), p * s = Identity_G1
;                                 => (mod s r) = 0                          [nil]
;  G1 subgroup check and encoding (A.2.8, A.2.9, A.6.2.4.1: P = 48 octets):
;   curve-g1-subgroup-check       subgroup_check_G1(p) = VALID if p is a point of G1, else
;                                 INVALID (BBS-15 §4.2.5.3's definition)
;   curve-g1p-not-nil, curve-g1p-not-invalid   NIL and :INVALID are not points of G1
;   curve-g1-encode-octets        point_to_octets_E1(p) is an octet string
;   curve-g1-encode-len           of 48 octets
;   curve-g1-decode-encode        (P p) => octets_to_point_E1(point_to_octets_E1(p)) = p
;  G2: the same, with mm-g2p, mm-g2-identity, mm-g2-add, mm-g2-neg, mm-g2-mul, a 96-octet
;   encoding (A.6.2.4.7), and BP2 (A.2.6):
;   curve-g2p-of-bp2              (mm-g2p (mm-g2-bp2))
;   curve-g2-bp2-nonidentity      BP2 != Identity_G2
;  GT (A.2.5: "the target multiplicative subgroup of order r"; an abelian group):
;   curve-gtp-booleanp, curve-gtp-of-identity, curve-gtp-of-mul, curve-gtp-of-inv,
;   curve-gt-mul-assoc, curve-gt-mul-comm, curve-gt-mul-identity, curve-gt-mul-inv
;  The pairing h (A.2.5: "non-degenerate bilinear"):
;   curve-gtp-of-pairing          (mm-gtp (mm-pairing p q))
;   (G1 x) is (mm-g1p x), (G2 x) is (mm-g2p x):
;   curve-pairing-add-left        (G1 p) (G1 p2) (G2 q)  => h(p + p2, q) = h(p, q) h(p2, q)
;   curve-pairing-add-right       (G1 p) (G2 q) (G2 q2)  => h(p, q + q2) = h(p, q) h(p, q2)
;   curve-pairing-mul             (G1 p) (G2 q) (integerp s) => h(p * s, q) = h(p, q * s)
;   curve-pairing-nondegenerate   (G1 p), h(p, BP2) = Identity_GT => p = Identity_G1  [nil]
;  Cyclicity (the extension of G-1, part of G-1; used by NP-9 and NP-2). G1 and G2 are
;  cyclic: every point is a multiple of the
;  generator. Purely algebraic (A.2.5: "prime-order subgroup", a group of prime order is
;  cyclic); nothing about BLS12-381's equations. (mm-g1-gen) is a fixed generator of G1 (the
;  model does not say which point; it need not be P1, whose being other than the identity is
;  not a constraint); (dlog1 p) and (dlog2 w) are discrete logarithms, functions of the point
;  only (no procedure of the profile computes them; they name the values for the theorems):
;   curve-g1p-of-gen              (mm-g1p (mm-g1-gen))
;   curve-g1-gen-nonidentity      (mm-g1-gen) != Identity_G1
;   curve-dlog1-range             (natp (dlog1 p)), (dlog1 p) < r              [type, linear]
;   curve-g1-cyclic               (P p)  => (mm-g1-gen) * (dlog1 p) = p          [nil]
;   curve-dlog2-range             (natp (dlog2 w)), (dlog2 w) < r              [type, linear]
;   curve-g2-cyclic               (mm-g2p w) => BP2 * (dlog2 w) = w               [nil]
;
; The local witness shows that the constraints are consistent: G1 = G2 = GT = Z_r (the
; integers 0..r-1, Kestrel's prime fields), GT written additively, P1 = BP2 = 1, the generator
; of G1 is 1, dlog1(p) = p and dlog2(w) = w on points (0 elsewhere),
; h(a, b) = a b mod r, point_to_octets = I2OSP(x, 48) (resp. 96), octets_to_point = OS2IP on
; strings of that length whose value is below r, INVALID otherwise. r is prime (Kestrel's
; Pratt certificate), which gives the prime-order constraints.

(in-package "ETSI-CD")

(include-book "std/typed-lists/unsigned-byte-listp" :dir :system)
(local (include-book "kestrel/prime-fields/prime-fields" :dir :system))
(local (include-book "kestrel/prime-fields/prime-fields-rules" :dir :system))
(local (include-book "kestrel/crypto/primes/bls12-381-prime" :dir :system))
(local (include-book "kestrel/bv-lists/packbv-and-unpackbv" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; A.5.1: r, the order of G1, G2 and GT (the same constant as etsi/encoding.lisp's *r* and
;; mm/hash.lisp's *mm-r*).
(defconst *r* #x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001)

;; ---------------------------------------------------------------------------------------------
;; The witness's arithmetic (local)

(local
 (defthm curve-primep-r
   (dm::primep *r*)
   :hints (("Goal" :use primes::primep-of-bls12-381-scalar-field-prime-constant
            :in-theory (disable (:e dm::primep))))))

(local
 (defthm curve-w-mul-of-plus
   (implies (and (integerp a) (integerp b))
            (equal (pfield::mul x (+ a b) *r*)
                   (pfield::add (pfield::mul x a *r*) (pfield::mul x b *r*) *r*)))
   :hints (("Goal" :use ((:instance pfield::mul-of-add-arg2
                                    (pfield::x x) (pfield::y1 a) (pfield::y2 b)
                                    (pfield::p *r*)))
            :in-theory (e/d (pfield::add) (pfield::mul-of-add-arg2))))))

(local
 (defthm curve-w-mul-of-times
   (implies (and (integerp a) (integerp b))
            (equal (pfield::mul x (* a b) *r*)
                   (pfield::mul x (pfield::mul a b *r*) *r*)))
   :hints (("Goal" :in-theory (enable pfield::mul)))))

(local
 (defthm curve-w-encode-decode
   (implies (and (natp x) (< x (expt 2 (* 8 n))) (natp n))
            (equal (acl2::packbv n 8 (acl2::unpackbv n 8 x)) x))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

;; ---------------------------------------------------------------------------------------------
;; The model

(encapsulate
  (;; G1 (A.2.5, A.2.6, A.2.7)
   ((mm-g1p *) => *)                    ; x is a point of G1
   ((mm-g1-identity) => *)              ; Identity_G1
   ((mm-g1-p1) => *)                    ; P1
   ((mm-g1-add * *) => *)               ; P + Q
   ((mm-g1-neg *) => *)                 ; -P
   ((mm-g1-mul * *) => *)               ; P * s (point first, as the text writes it)
   ;; subgroup_check_G1, point_to_octets_E1, octets_to_point_E1 (A.2.8, A.2.9)
   ((mm-subgroup-check-g1 *) => *)
   ((mm-point-to-octets-e1 *) => *)
   ((mm-octets-to-point-e1 *) => *)
   ;; G2
   ((mm-g2p *) => *)
   ((mm-g2-identity) => *)
   ((mm-g2-bp2) => *)                   ; BP2
   ((mm-g2-add * *) => *)
   ((mm-g2-neg *) => *)
   ((mm-g2-mul * *) => *)               ; P * s in G2 (the text's "SK * BP2" is (mm-g2-mul BP2 SK))
   ((mm-subgroup-check-g2 *) => *)
   ((mm-point-to-octets-e2 *) => *)
   ((mm-octets-to-point-e2 *) => *)
   ;; GT (multiplicative)
   ((mm-gtp *) => *)
   ((mm-gt-identity) => *)              ; Identity_GT
   ((mm-gt-mul * *) => *)
   ((mm-gt-inv *) => *)
   ;; the pairing h : G1 x G2 -> GT
   ((mm-pairing * *) => *)
   ;; cyclicity (G-1's extension): a generator of G1 and the discrete logarithms
   ((mm-g1-gen) => *)
   ((dlog1 *) => *)
   ((dlog2 *) => *))

  ;; The witness: Z_r.
  (local (defun mm-g1p (x) (pfield::fep x *r*)))
  (local (defun mm-g1-identity () 0))
  (local (defun mm-g1-p1 () 1))
  (local (defun mm-g1-add (p q) (pfield::add p q *r*)))
  (local (defun mm-g1-neg (p) (pfield::neg p *r*)))
  (local (defun mm-g1-mul (p s) (pfield::mul p s *r*)))
  (local (defun mm-subgroup-check-g1 (p) (if (mm-g1p p) :valid :invalid)))
  (local (defun mm-point-to-octets-e1 (p) (acl2::unpackbv 48 8 p)))
  (local (defun mm-octets-to-point-e1 (s)
           (if (and (acl2::unsigned-byte-listp 8 s)
                    (equal (len s) 48)
                    (< (acl2::packbv 48 8 s) *r*))
               (acl2::packbv 48 8 s)
             :invalid)))

  (local (defun mm-g2p (x) (pfield::fep x *r*)))
  (local (defun mm-g2-identity () 0))
  (local (defun mm-g2-bp2 () 1))
  (local (defun mm-g2-add (p q) (pfield::add p q *r*)))
  (local (defun mm-g2-neg (p) (pfield::neg p *r*)))
  (local (defun mm-g2-mul (p s) (pfield::mul p s *r*)))
  (local (defun mm-subgroup-check-g2 (p) (if (mm-g2p p) :valid :invalid)))
  (local (defun mm-point-to-octets-e2 (p) (acl2::unpackbv 96 8 p)))
  (local (defun mm-octets-to-point-e2 (s)
           (if (and (acl2::unsigned-byte-listp 8 s)
                    (equal (len s) 96)
                    (< (acl2::packbv 96 8 s) *r*))
               (acl2::packbv 96 8 s)
             :invalid)))

  (local (defun mm-gtp (x) (pfield::fep x *r*)))
  (local (defun mm-gt-identity () 0))
  (local (defun mm-gt-mul (x y) (pfield::add x y *r*)))
  (local (defun mm-gt-inv (x) (pfield::neg x *r*)))

  (local (defun mm-pairing (p q) (pfield::mul p q *r*)))

  (local (defun mm-g1-gen () 1))
  (local (defun dlog1 (p) (if (pfield::fep p *r*) p 0)))
  (local (defun dlog2 (w) (if (pfield::fep w *r*) w 0)))

  (local (in-theory (disable pfield::fep)))

  ;; ------------------------------------------------------------------------------------------
  ;; G1

  (defthm curve-g1p-booleanp
    (booleanp (mm-g1p x))
    :rule-classes :type-prescription)

  (defthm curve-g1p-of-identity
    (mm-g1p (mm-g1-identity)))

  (defthm curve-g1p-of-p1
    (mm-g1p (mm-g1-p1)))

  (defthm curve-g1p-of-add
    (mm-g1p (mm-g1-add p q)))

  (defthm curve-g1p-of-neg
    (mm-g1p (mm-g1-neg p)))

  (defthm curve-g1p-of-mul
    (mm-g1p (mm-g1-mul p s)))

  (defthm curve-g1-mul-mod
    (equal (mm-g1-mul p s)
           (mm-g1-mul p (mod (ifix s) *r*)))
    :rule-classes nil)

  (defthm curve-g1-add-assoc
    (implies (and (mm-g1p p) (mm-g1p q) (mm-g1p z))
             (equal (mm-g1-add (mm-g1-add p q) z)
                    (mm-g1-add p (mm-g1-add q z)))))

  (defthm curve-g1-add-comm
    (implies (and (mm-g1p p) (mm-g1p q))
             (equal (mm-g1-add p q)
                    (mm-g1-add q p))))

  (defthm curve-g1-add-identity
    (implies (mm-g1p p)
             (equal (mm-g1-add p (mm-g1-identity)) p)))

  (defthm curve-g1-add-neg
    (implies (mm-g1p p)
             (equal (mm-g1-add p (mm-g1-neg p)) (mm-g1-identity))))

  (defthm curve-g1-mul-add-point
    (implies (and (mm-g1p p) (mm-g1p q) (integerp s))
             (equal (mm-g1-mul (mm-g1-add p q) s)
                    (mm-g1-add (mm-g1-mul p s) (mm-g1-mul q s)))))

  (defthm curve-g1-mul-add-scalar
    (implies (and (mm-g1p p) (integerp a) (integerp b))
             (equal (mm-g1-mul p (+ a b))
                    (mm-g1-add (mm-g1-mul p a) (mm-g1-mul p b)))))

  (defthm curve-g1-mul-mul
    (implies (and (mm-g1p p) (integerp a) (integerp b))
             (equal (mm-g1-mul (mm-g1-mul p a) b)
                    (mm-g1-mul p (* a b)))))

  (defthm curve-g1-mul-1
    (implies (mm-g1p p)
             (equal (mm-g1-mul p 1) p)))

  (defthm curve-g1-prime-order
    (implies (and (mm-g1p p)
                  (not (equal p (mm-g1-identity)))
                  (integerp s)
                  (equal (mm-g1-mul p s) (mm-g1-identity)))
             (equal (mod s *r*) 0))
    :rule-classes nil
    :hints (("Goal" :use (:instance pfield::equal-of-0-and-mul-gen
                                    (pfield::x p) (pfield::y s) (pfield::p *r*))
             :in-theory (disable pfield::equal-of-0-and-mul-gen
                                 pfield::equal-of-0-and-mul))))

  ;; G1: subgroup check and encoding

  (defthm curve-g1-subgroup-check
    (equal (mm-subgroup-check-g1 p)
           (if (mm-g1p p) :valid :invalid)))

  (defthm curve-g1p-not-nil
    (not (mm-g1p nil)))

  (defthm curve-g1p-not-invalid
    (not (mm-g1p :invalid)))

  (defthm curve-g1-encode-octets
    (acl2::unsigned-byte-listp 8 (mm-point-to-octets-e1 p)))

  (defthm curve-g1-encode-len
    (equal (len (mm-point-to-octets-e1 p)) 48))

  (defthm curve-g1-decode-encode
    (implies (mm-g1p p)
             (equal (mm-octets-to-point-e1 (mm-point-to-octets-e1 p)) p)))

  ;; ------------------------------------------------------------------------------------------
  ;; G2

  (defthm curve-g2p-booleanp
    (booleanp (mm-g2p x))
    :rule-classes :type-prescription)

  (defthm curve-g2p-of-identity
    (mm-g2p (mm-g2-identity)))

  (defthm curve-g2p-of-bp2
    (mm-g2p (mm-g2-bp2)))

  (defthm curve-g2-bp2-nonidentity
    (not (equal (mm-g2-bp2) (mm-g2-identity))))

  (defthm curve-g2p-of-add
    (mm-g2p (mm-g2-add p q)))

  (defthm curve-g2p-of-neg
    (mm-g2p (mm-g2-neg p)))

  (defthm curve-g2p-of-mul
    (mm-g2p (mm-g2-mul p s)))

  (defthm curve-g2-mul-mod
    (equal (mm-g2-mul p s)
           (mm-g2-mul p (mod (ifix s) *r*)))
    :rule-classes nil)

  (defthm curve-g2-add-assoc
    (implies (and (mm-g2p p) (mm-g2p q) (mm-g2p z))
             (equal (mm-g2-add (mm-g2-add p q) z)
                    (mm-g2-add p (mm-g2-add q z)))))

  (defthm curve-g2-add-comm
    (implies (and (mm-g2p p) (mm-g2p q))
             (equal (mm-g2-add p q)
                    (mm-g2-add q p))))

  (defthm curve-g2-add-identity
    (implies (mm-g2p p)
             (equal (mm-g2-add p (mm-g2-identity)) p)))

  (defthm curve-g2-add-neg
    (implies (mm-g2p p)
             (equal (mm-g2-add p (mm-g2-neg p)) (mm-g2-identity))))

  (defthm curve-g2-mul-add-point
    (implies (and (mm-g2p p) (mm-g2p q) (integerp s))
             (equal (mm-g2-mul (mm-g2-add p q) s)
                    (mm-g2-add (mm-g2-mul p s) (mm-g2-mul q s)))))

  (defthm curve-g2-mul-add-scalar
    (implies (and (mm-g2p p) (integerp a) (integerp b))
             (equal (mm-g2-mul p (+ a b))
                    (mm-g2-add (mm-g2-mul p a) (mm-g2-mul p b)))))

  (defthm curve-g2-mul-mul
    (implies (and (mm-g2p p) (integerp a) (integerp b))
             (equal (mm-g2-mul (mm-g2-mul p a) b)
                    (mm-g2-mul p (* a b)))))

  (defthm curve-g2-mul-1
    (implies (mm-g2p p)
             (equal (mm-g2-mul p 1) p)))

  (defthm curve-g2-prime-order
    (implies (and (mm-g2p p)
                  (not (equal p (mm-g2-identity)))
                  (integerp s)
                  (equal (mm-g2-mul p s) (mm-g2-identity)))
             (equal (mod s *r*) 0))
    :rule-classes nil
    :hints (("Goal" :use (:instance pfield::equal-of-0-and-mul-gen
                                    (pfield::x p) (pfield::y s) (pfield::p *r*))
             :in-theory (disable pfield::equal-of-0-and-mul-gen
                                 pfield::equal-of-0-and-mul))))

  ;; G2: subgroup check and encoding

  (defthm curve-g2-subgroup-check
    (equal (mm-subgroup-check-g2 p)
           (if (mm-g2p p) :valid :invalid)))

  (defthm curve-g2p-not-nil
    (not (mm-g2p nil)))

  (defthm curve-g2p-not-invalid
    (not (mm-g2p :invalid)))

  (defthm curve-g2-encode-octets
    (acl2::unsigned-byte-listp 8 (mm-point-to-octets-e2 p)))

  (defthm curve-g2-encode-len
    (equal (len (mm-point-to-octets-e2 p)) 96))

  (defthm curve-g2-decode-encode
    (implies (mm-g2p p)
             (equal (mm-octets-to-point-e2 (mm-point-to-octets-e2 p)) p)))

  ;; ------------------------------------------------------------------------------------------
  ;; GT

  (defthm curve-gtp-booleanp
    (booleanp (mm-gtp x))
    :rule-classes :type-prescription)

  (defthm curve-gtp-of-identity
    (mm-gtp (mm-gt-identity)))

  (defthm curve-gtp-of-mul
    (mm-gtp (mm-gt-mul x y)))

  (defthm curve-gtp-of-inv
    (mm-gtp (mm-gt-inv x)))

  (defthm curve-gt-mul-assoc
    (implies (and (mm-gtp x) (mm-gtp y) (mm-gtp z))
             (equal (mm-gt-mul (mm-gt-mul x y) z)
                    (mm-gt-mul x (mm-gt-mul y z)))))

  (defthm curve-gt-mul-comm
    (implies (and (mm-gtp x) (mm-gtp y))
             (equal (mm-gt-mul x y)
                    (mm-gt-mul y x))))

  (defthm curve-gt-mul-identity
    (implies (mm-gtp x)
             (equal (mm-gt-mul x (mm-gt-identity)) x)))

  (defthm curve-gt-mul-inv
    (implies (mm-gtp x)
             (equal (mm-gt-mul x (mm-gt-inv x)) (mm-gt-identity))))

  ;; ------------------------------------------------------------------------------------------
  ;; The pairing

  (defthm curve-gtp-of-pairing
    (mm-gtp (mm-pairing p q)))

  (defthm curve-pairing-add-left
    (implies (and (mm-g1p p) (mm-g1p p2) (mm-g2p q))
             (equal (mm-pairing (mm-g1-add p p2) q)
                    (mm-gt-mul (mm-pairing p q) (mm-pairing p2 q)))))

  (defthm curve-pairing-add-right
    (implies (and (mm-g1p p) (mm-g2p q) (mm-g2p q2))
             (equal (mm-pairing p (mm-g2-add q q2))
                    (mm-gt-mul (mm-pairing p q) (mm-pairing p q2)))))

  (defthm curve-pairing-mul
    (implies (and (mm-g1p p) (mm-g2p q) (integerp s))
             (equal (mm-pairing (mm-g1-mul p s) q)
                    (mm-pairing p (mm-g2-mul q s))))
    :hints (("Goal" :in-theory (disable pfield::mul-associative)
             :use ((:instance pfield::mul-associative
                              (pfield::x p) (pfield::y s) (pfield::z q) (pfield::p *r*))
                   (:instance pfield::mul-associative
                              (pfield::x p) (pfield::y q) (pfield::z s) (pfield::p *r*))))))

  (defthm curve-pairing-nondegenerate
    (implies (and (mm-g1p p)
                  (equal (mm-pairing p (mm-g2-bp2)) (mm-gt-identity)))
             (equal p (mm-g1-identity)))
    :rule-classes nil)

  ;; ------------------------------------------------------------------------------------------
  ;; Cyclicity (G-1's extension): G1 and G2 are cyclic

  (defthm curve-g1p-of-gen
    (mm-g1p (mm-g1-gen)))

  (defthm curve-g1-gen-nonidentity
    (not (equal (mm-g1-gen) (mm-g1-identity))))

  (defthm curve-dlog1-range
    (and (natp (dlog1 p))
         (< (dlog1 p) *r*))
    :rule-classes ((:type-prescription :corollary (natp (dlog1 p)))
                   (:linear :corollary (< (dlog1 p) *r*))))

  (defthm curve-g1-cyclic
    (implies (mm-g1p p)
             (equal (mm-g1-mul (mm-g1-gen) (dlog1 p)) p))
    :rule-classes nil
    :hints (("Goal" :in-theory (enable pfield::fep))))

  (defthm curve-dlog2-range
    (and (natp (dlog2 w))
         (< (dlog2 w) *r*))
    :rule-classes ((:type-prescription :corollary (natp (dlog2 w)))
                   (:linear :corollary (< (dlog2 w) *r*))))

  (defthm curve-g2-cyclic
    (implies (mm-g2p w)
             (equal (mm-g2-mul (mm-g2-bp2) (dlog2 w)) w))
    :rule-classes nil
    :hints (("Goal" :in-theory (enable pfield::fep)))))

;; The constraints are disabled: books enable the theory CURVE-LAWS (below) or prove the rules
;; they use under their own names (mm/group.lisp, etsi/encoding.lisp, cd7/recompute.lisp).
(in-theory (disable curve-g1p-booleanp curve-g1p-of-identity curve-g1p-of-p1 curve-g1p-of-add
                    curve-g1p-of-neg curve-g1p-of-mul curve-g1-add-assoc curve-g1-add-comm
                    curve-g1-add-identity curve-g1-add-neg curve-g1-mul-add-point
                    curve-g1-mul-add-scalar curve-g1-mul-mul curve-g1-mul-1
                    curve-g1-subgroup-check curve-g1p-not-nil curve-g1p-not-invalid
                    curve-g1-encode-octets curve-g1-encode-len curve-g1-decode-encode
                    curve-g2p-booleanp curve-g2p-of-identity curve-g2p-of-bp2
                    curve-g2-bp2-nonidentity curve-g2p-of-add curve-g2p-of-neg curve-g2p-of-mul
                    curve-g2-add-assoc curve-g2-add-comm curve-g2-add-identity curve-g2-add-neg
                    curve-g2-mul-add-point curve-g2-mul-add-scalar curve-g2-mul-mul
                    curve-g2-mul-1 curve-g2-subgroup-check curve-g2p-not-nil
                    curve-g2p-not-invalid curve-g2-encode-octets curve-g2-encode-len
                    curve-g2-decode-encode
                    curve-gtp-booleanp curve-gtp-of-identity curve-gtp-of-mul curve-gtp-of-inv
                    curve-gt-mul-assoc curve-gt-mul-comm curve-gt-mul-identity curve-gt-mul-inv
                    curve-gtp-of-pairing curve-pairing-add-left curve-pairing-add-right
                    curve-pairing-mul
                    curve-g1p-of-gen curve-g1-gen-nonidentity curve-dlog1-range
                    curve-dlog2-range))

;; The rules of the model, for books that reason about the algebra. Enable with
;;   (in-theory (enable curve-laws))
;; (curve-g1-mul-mod, curve-g2-mul-mod, the prime-order constraints and
;; curve-pairing-nondegenerate have no rule class: use them with :use. The cyclicity
;; constraints are not in the theory: curve-g1-cyclic and curve-g2-cyclic have no rule class,
;; and curve-g1p-of-gen, curve-g1-gen-nonidentity, curve-dlog1-range, curve-dlog2-range are
;; disabled; enable or :use them.)
(deftheory curve-laws
  '(curve-g1p-booleanp curve-g1p-of-identity curve-g1p-of-p1 curve-g1p-of-add
    curve-g1p-of-neg curve-g1p-of-mul curve-g1-add-assoc curve-g1-add-comm
    curve-g1-add-identity curve-g1-add-neg curve-g1-mul-add-point
    curve-g1-mul-add-scalar curve-g1-mul-mul curve-g1-mul-1
    curve-g1-subgroup-check curve-g1p-not-nil curve-g1p-not-invalid
    curve-g1-encode-octets curve-g1-encode-len curve-g1-decode-encode
    curve-g2p-booleanp curve-g2p-of-identity curve-g2p-of-bp2
    curve-g2-bp2-nonidentity curve-g2p-of-add curve-g2p-of-neg curve-g2p-of-mul
    curve-g2-add-assoc curve-g2-add-comm curve-g2-add-identity curve-g2-add-neg
    curve-g2-mul-add-point curve-g2-mul-add-scalar curve-g2-mul-mul
    curve-g2-mul-1 curve-g2-subgroup-check curve-g2p-not-nil
    curve-g2p-not-invalid curve-g2-encode-octets curve-g2-encode-len
    curve-g2-decode-encode
    curve-gtp-booleanp curve-gtp-of-identity curve-gtp-of-mul curve-gtp-of-inv
    curve-gt-mul-assoc curve-gt-mul-comm curve-gt-mul-identity curve-gt-mul-inv
    curve-gtp-of-pairing curve-pairing-add-left curve-pairing-add-right
    curve-pairing-mul))

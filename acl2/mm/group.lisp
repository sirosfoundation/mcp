; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Abstract groups and curve primitives for the CoreSign/CoreVerify model of the ETSI profile
; "BBS with Committed Disclosures" (TS 119 476-2 Annex A): G1, G2, GT and the pairing (A.2.5,
; A.2.6), the point encodings and subgroup checks (A.2.8, A.2.9), hash_to_curve_g1 (A.2.8)
; and the scalar inverse (A.2.7).
;
; Group values are opaque. The groups, the pairing, the encodings and the
; subgroup checks are the curve model of ../curve/model.lisp (G-1), one model for every book of
; the package; its functions carry this book's names (mm-g1p, mm-g1-add, mm-g1-mul, ...). Its
; constraints are algebraic (G1 and G2 are Z_r-modules of prime order r, GT is an abelian
; group, the pairing is bilinear and nondegenerate at BP2) and the text's statements about the
; encodings, so every theorem about the model holds for every interpretation that satisfies
; them, in particular for BLS12-381. No group arithmetic is executed.
;
; The constraints are disabled in the model (theory CURVE-LAWS). This book proves from them,
; under its own names, the facts the MM-1 proofs use:
;  - closure: the identity, P1, P + Q and P * s are points of G1;
;  - associativity of +, and the identity is neutral on the right (A.2.5: G1 is a group);
;  - prime order (A.2.5): P * s = Identity_G1 for a point P != Identity_G1 only if
;    s = 0 mod r;
;  - the encodings' octet strings and lengths, and the values of the subgroup checks.
; "P - Q" (A.2.7) is P + (-Q) (the macro mm-g1-sub); hash_to_curve_g1 is constrained here
; (a point of G1).

(in-package "ETSI-CD")

(include-book "messages")
(include-book "../curve/model")
(include-book "kestrel/prime-fields/inv" :dir :system)
(include-book "kestrel/crypto/primes/bls12-381-prime" :dir :system)
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; G1, G2, GT, the pairing, the encodings and the subgroup checks: the curve model
;; (../curve/model.lisp, G-1), whose function names are this book's. Its constraints are
;; disabled there; the theorems below are the facts this book uses, proved from them.
;;
;; G1 (A.2.5, A.2.6, A.2.7)
;; (mm-g1p x):        x is a point of G1 (the element test of in_g1, A.2.2)
;; (mm-g1-identity):  Identity_G1
;; (mm-g1-p1):        P1, the ciphersuite's fixed point (A.2.6)
;; (mm-g1-add p q):   P + Q
;; (mm-g1-neg p):     -P
;; (mm-g1-mul p s):   P * s, scalar multiplication (A.2.7)

(defthm mm-booleanp-of-g1p
  (booleanp (mm-g1p x))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable curve-g1p-booleanp))))

(defthm mm-g1p-of-g1-identity
  (mm-g1p (mm-g1-identity))
  :hints (("Goal" :in-theory (enable curve-g1p-of-identity))))

(defthm mm-g1p-of-g1-p1
  (mm-g1p (mm-g1-p1))
  :hints (("Goal" :in-theory (enable curve-g1p-of-p1))))

(defthm mm-g1p-of-g1-add
  (mm-g1p (mm-g1-add p q))
  :hints (("Goal" :in-theory (enable curve-g1p-of-add))))

(defthm mm-g1p-of-g1-mul
  (mm-g1p (mm-g1-mul p s))
  :hints (("Goal" :in-theory (enable curve-g1p-of-mul))))

(defthm mm-g1-add-associative
  (implies (and (mm-g1p p) (mm-g1p q) (mm-g1p s))
           (equal (mm-g1-add (mm-g1-add p q) s)
                  (mm-g1-add p (mm-g1-add q s))))
  :hints (("Goal" :in-theory (enable curve-g1-add-assoc))))

(defthm mm-g1-add-identity-right
  (implies (mm-g1p p)
           (equal (mm-g1-add p (mm-g1-identity)) p))
  :hints (("Goal" :in-theory (enable curve-g1-add-identity))))

(defthm mm-g1-mul-nonidentity
  (implies (and (mm-g1p p)
                (not (equal p (mm-g1-identity)))
                (integerp s)
                (not (equal (mod s *mm-r*) 0)))
           (not (equal (mm-g1-mul p s) (mm-g1-identity))))
  :hints (("Goal" :use curve-g1-prime-order)))

;; P - Q (A.2.7), used in CoreVerify's h(A * e - B, BP2): P + (-Q).
(defmacro mm-g1-sub (p q)
  `(mm-g1-add ,p (mm-g1-neg ,q)))

;; ---------------------------------------------------------------------------------------------
;; Point encoding of E1 (A.2.9) and the G1 subgroup check (A.2.8)
;;
;; (mm-point-to-octets-e1 p): point_to_octets_E1, a P-octet string (P = 48, A.6.2.4.1)
;; (mm-octets-to-point-e1 s): octets_to_point_E1: a point of E1, or :INVALID
;; (mm-subgroup-check-g1 p):  subgroup_check_G1: :VALID or :INVALID (BBS-15 §4.2.5.3:
;;                            "returns VALID if P is a valid point of the G1 subgroup,
;;                            otherwise it returns INVALID")

(defthm mm-octetsp-of-point-to-octets-e1
  (mm-octetsp (mm-point-to-octets-e1 p))
  :hints (("Goal" :in-theory (enable curve-g1-encode-octets))))

(defthm mm-len-of-point-to-octets-e1
  (equal (len (mm-point-to-octets-e1 p)) 48)
  :hints (("Goal" :in-theory (enable curve-g1-encode-len))))

(defthm mm-subgroup-check-g1-values
  (or (equal (mm-subgroup-check-g1 p) :valid)
      (equal (mm-subgroup-check-g1 p) :invalid))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable curve-g1-subgroup-check))))

;; ---------------------------------------------------------------------------------------------
;; G2 (A.2.5, A.2.6), its encoding (A.2.9) and subgroup check (A.2.8)
;;
;; (mm-g2p x), (mm-g2-identity), (mm-g2-bp2): a point of G2, Identity_G2, BP2
;; (mm-g2-add p q), (mm-g2-neg p): P + Q, -P in G2
;; (mm-g2-mul p s):            P * s in G2 (the text's "SK * BP2" is (mm-g2-mul BP2 SK))
;; (mm-point-to-octets-e2 p):  point_to_octets_E2, a 96-octet string (A.6.2.4.7)
;; (mm-octets-to-point-e2 s):  octets_to_point_E2: a point of E2, or :INVALID
;; (mm-subgroup-check-g2 p):   subgroup_check_G2: :VALID or :INVALID

(defthm mm-octetsp-of-point-to-octets-e2
  (mm-octetsp (mm-point-to-octets-e2 p))
  :hints (("Goal" :in-theory (enable curve-g2-encode-octets))))

(defthm mm-len-of-point-to-octets-e2
  (equal (len (mm-point-to-octets-e2 p)) 96)
  :hints (("Goal" :in-theory (enable curve-g2-encode-len))))

(defthm mm-subgroup-check-g2-values
  (or (equal (mm-subgroup-check-g2 p) :valid)
      (equal (mm-subgroup-check-g2 p) :invalid))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable curve-g2-subgroup-check))))

;; ---------------------------------------------------------------------------------------------
;; GT and the pairing h (A.2.5): (mm-gtp x), (mm-gt-identity), (mm-gt-mul x y),
;; (mm-gt-inv x), (mm-pairing p q), constrained in the curve model. CoreVerify of this
;; profile, of BBS-12 and of BBS-15 evaluate the same pairing expression, so the MM-1 proofs
;; use none of their properties.

;; ---------------------------------------------------------------------------------------------
;; hash_to_curve_g1(msg, dst) (A.2.8): a point of G1. The witness, P1 * OS2IP(msg), is not
;; constant, so that create_generators can succeed in it.

(encapsulate
  (((mm-hash-to-curve-g1 * *) => *))
  (local (defun mm-hash-to-curve-g1 (msg dst)
           (declare (ignore dst))
           (mm-g1-mul (mm-g1-p1) (mm-os2ip msg))))
  (defthm mm-g1p-of-hash-to-curve-g1
    (mm-g1p (mm-hash-to-curve-g1 msg dst))))

;; ---------------------------------------------------------------------------------------------
;; inverse(s) (A.2.7): the multiplicative inverse in the field of integers mod r ("Operations
;; on scalars of Z_r (including inverse(s)) are performed in the finite field modulo r",
;; A.2.4). BBS-15 §3.6.1 writes it 1/s. Kestrel's pfield::inv; r is prime by Kestrel's
;; Pratt certificate (kestrel/crypto/primes/bls12-381-prime). inverse(0) is not used by this
;; profile (CoreSign rejects SK + e = 0 mod r first); pfield::inv returns 0 there.
(defun mm-inverse (s)
  (pfield::inv (mod (ifix s) *mm-r*) *mm-r*))

(defthm mm-primep-r
  (dm::primep *mm-r*)
  :hints (("Goal" :use primes::primep-of-bls12-381-scalar-field-prime-constant)))

(defthm mm-inverse-nonzero
  (implies (and (integerp s)
                (not (equal (mod s *mm-r*) 0)))
           (and (natp (mm-inverse s))
                (< (mm-inverse s) *mm-r*)
                (not (equal (mod (mm-inverse s) *mm-r*) 0))))
  :hints (("Goal" :use ((:instance pfield::not-equal-of-inv-and-0
                                   (pfield::a (mod s *mm-r*))
                                   (pfield::p *mm-r*))
                        (:instance pfield::<-of-inv
                                   (pfield::x (mod s *mm-r*))
                                   (pfield::p *mm-r*))
                        mm-primep-r)
           :in-theory (disable pfield::not-equal-of-inv-and-0 mm-primep-r (:e dm::primep)))))

(in-theory (disable mm-inverse))

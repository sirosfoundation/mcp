; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Octet encodings of the ETSI profile "BBS with Committed Disclosures" (TS 119 476-2 Annex A),
; shared by the CD-5 and CD-6 books: the constants of A.5.1 and A.6.2.4.1, I2OSP and OS2IP
; (A.2.3), the scalar and index predicates of A.6.1.4, an abstract G1 with its point encoding
; (A.2.5, A.2.9), decode_G1 (A.6.2.4.7) and serialize (A.6.2.4.2).
;
; Representation.
;  - An octet string is a true list of naturals below 256 (acl2::unsigned-byte-listp 8).
;  - INVALID is the keyword :INVALID and ABORT is :ABORT. Neither is an octet string.
;  - A point is an object of an abstract type: G1, the identity, point_to_octets_E1 and
;    octets_to_point_E1 are the functions of the curve model (../curve/model.lisp, G-1),
;    constrained functions; the CD-5 and CD-6 theorems use only the canonical-encoding facts
;    the text states (below), so they hold for every implementation of G1 with those
;    properties. No group operation is used here.

(in-package "ETSI-CD")

(include-book "kestrel/bv-lists/packbv-and-unpackbv" :dir :system)
(include-book "std/typed-lists/unsigned-byte-listp" :dir :system)
(include-book "../curve/model")
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Constants (A.5.1, A.6.2.4.1)

;; A.5.1: the BLS12-381 group order r, common to both ciphersuites.
(defconst *r* #x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001)

;; A.5.1, A.6.2.4.1: P = octet_point_length, S = octet_scalar_length (both ciphersuites).
(defconst *p-len* 48)
(defconst *s-len* 32)

;; A.6.2.4.1: "unsigned count fields use eight octets"; A.5.1: counts are 64-bit unsigned.
(defconst *u64-max* (- (expt 2 64) 1))

;; ---------------------------------------------------------------------------------------------
;; I2OSP and OS2IP (A.2.3, RFC 8017), big-endian, on Kestrel's packbv and unpackbv.

;; A.2.3 I2OSP(x, n): the big-endian n-octet string of x. RFC 8017 fails when
;; x >= 256^n; every caller in this model establishes x < 256^n first (A.6.2.4.2).
(defun i2osp (x n)
  (acl2::unpackbv n 8 x))

;; A.2.3 OS2IP(x): the integer whose big-endian encoding is x, without reduction.
(defun os2ip (octets)
  (acl2::packbv (len octets) 8 octets))

(defthm len-of-i2osp
  (implies (natp n)
           (equal (len (i2osp x n)) n)))

(defthm unsigned-byte-listp-of-i2osp
  (acl2::unsigned-byte-listp 8 (i2osp x n)))

(defthm os2ip-of-i2osp
  (implies (and (natp n)
                (natp x)
                (< x (expt 2 (* 8 n))))
           (equal (os2ip (i2osp x n)) x))
  :hints (("Goal" :in-theory (enable unsigned-byte-p))))

(defthm i2osp-of-os2ip
  (implies (and (acl2::unsigned-byte-listp 8 octets)
                (equal n (len octets)))
           (equal (i2osp (os2ip octets) n) octets)))

(defthm natp-of-os2ip
  (natp (os2ip octets))
  :rule-classes :type-prescription)

(defthm unsigned-byte-p-of-os2ip
  (unsigned-byte-p (* 8 (len octets)) (os2ip octets)))

(defthm os2ip-upper-bound
  (< (os2ip octets) (expt 2 (* 8 (len octets))))
  :rule-classes :linear
  :hints (("Goal" :use unsigned-byte-p-of-os2ip
           :in-theory (e/d (unsigned-byte-p) (unsigned-byte-p-of-os2ip os2ip)))))

(in-theory (disable i2osp os2ip))

;; ---------------------------------------------------------------------------------------------
;; Scalars and indexes (A.6.1.4, A.2.2)

;; A.6.1.4 canonical_scalar(x): x is an integer with 0 <= x < r.
(defun canonical-scalar (x)
  (and (integerp x) (<= 0 x) (< x *r*)))

;; A.6.1.4 nonzero_scalar(x).
(defun nonzero-scalar (x)
  (and (canonical-scalar x) (not (equal x 0))))

;; A.6.1.4 valid_scalars(x): every element of x is canonical.
(defun valid-scalars (x)
  (if (endp x)
      t
    (and (canonical-scalar (car x))
         (valid-scalars (cdr x)))))

;; A.2.2 disjoint(I, J): no element appears in both I and J.
(defun disjoint (i j)
  (not (intersectp-equal i j)))

(defthm valid-scalars-of-append
  (equal (valid-scalars (append x y))
         (and (valid-scalars x) (valid-scalars y))))

;; I2OSP(x, S) is inverted by OS2IP on canonical scalars (r < 2^256).
(defthm os2ip-of-i2osp-scalar
  (implies (canonical-scalar x)
           (equal (os2ip (i2osp x *s-len*)) x)))

;; A.6.1.4 valid_indexes(I, L), the loop: every element is an integer in 0..L-1 and I is
;; strictly increasing.
(defun valid-indexes-loop (i l)
  (if (endp i)
      t
    (and (integerp (car i))
         (<= 0 (car i))
         (< (car i) l)
         (or (endp (cdr i))
             (< (car i) (cadr i)))
         (valid-indexes-loop (cdr i) l))))

;; A.6.1.4 valid_indexes(I, L).
(defun valid-indexes (i l)
  (and (not (> l (- (expt 2 64) 2)))
       (valid-indexes-loop i l)))

;; ---------------------------------------------------------------------------------------------
;; G1 and its point encoding (A.2.5, A.2.6, A.2.8, A.2.9): the curve model
;; (../curve/model.lisp, G-1), shared with mm/ and cd7/. This book's names are aliases
;; (macros, and macro aliases for theories) of the model's functions:
;;
;; (g1-pointp x) = (mm-g1p x): x is a point of G1, i.e. a point of E1 that passes
;;   subgroup_check_G1. It is the element test of in_g1 (A.2.2) and the subgroup check of
;;   decode_G1.
;; (identity-g1) = (mm-g1-identity): Identity_G1 (A.2.6).
;; (point-to-octets-e1 x) = (mm-point-to-octets-e1 x): point_to_octets_E1 (A.2.9), the
;;   canonical compressed encoding.
;; (octets-to-point-e1 s) = (mm-octets-to-point-e1 s): octets_to_point_E1 (A.2.9): a point of
;;   E1, or INVALID; INVALID is represented by a value that is not a point of G1 (neither NIL
;;   nor :INVALID is one), so decode_G1 rejects it.
;;
;; The facts this book uses, each a statement of the text, are proved below from the model's
;; constraints, under this book's names:
;;  - A.2.9, A.6.2.4.1: point_to_octets_E1 returns a P-octet string (P = 48);
;;  - A.2.9 (BBS-15 §1.2): octets_to_point_E1 returns the point whose canonical encoding is
;;    its input, so it inverts point_to_octets_E1 on G1;
;;  - no point of G1 is NIL (NIL encodes INVALID); Identity_G1 is a point of G1.

(defmacro g1-pointp (x) (list 'mm-g1p x))
(add-macro-alias g1-pointp mm-g1p)

(defmacro identity-g1 () '(mm-g1-identity))
(add-macro-alias identity-g1 mm-g1-identity)

(defmacro point-to-octets-e1 (x) (list 'mm-point-to-octets-e1 x))
(add-macro-alias point-to-octets-e1 mm-point-to-octets-e1)

(defmacro octets-to-point-e1 (s) (list 'mm-octets-to-point-e1 s))
(add-macro-alias octets-to-point-e1 mm-octets-to-point-e1)

(defthm booleanp-of-g1-pointp
  (booleanp (g1-pointp x))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable curve-g1p-booleanp))))

(defthm not-g1-pointp-of-nil
  (not (g1-pointp nil))
  :hints (("Goal" :in-theory (enable curve-g1p-not-nil))))

(defthm g1-pointp-of-identity-g1
  (g1-pointp (identity-g1))
  :hints (("Goal" :in-theory (enable curve-g1p-of-identity))))

(defthm unsigned-byte-listp-of-point-to-octets-e1
  (implies (g1-pointp x)
           (acl2::unsigned-byte-listp 8 (point-to-octets-e1 x)))
  :hints (("Goal" :in-theory (enable curve-g1-encode-octets))))

(defthm len-of-point-to-octets-e1
  (implies (g1-pointp x)
           (equal (len (point-to-octets-e1 x)) *p-len*))
  :hints (("Goal" :in-theory (enable curve-g1-encode-len))))

(defthm octets-to-point-e1-of-point-to-octets-e1
  (implies (g1-pointp x)
           (equal (octets-to-point-e1 (point-to-octets-e1 x)) x))
  :hints (("Goal" :in-theory (enable curve-g1-decode-encode))))

(defthm point-to-octets-e1-injective
  (implies (and (g1-pointp x)
                (g1-pointp y))
           (equal (equal (point-to-octets-e1 x) (point-to-octets-e1 y))
                  (equal x y)))
  :hints (("Goal" :use ((:instance octets-to-point-e1-of-point-to-octets-e1 (x x))
                        (:instance octets-to-point-e1-of-point-to-octets-e1 (x y)))
           :in-theory (disable octets-to-point-e1-of-point-to-octets-e1))))

(defthm true-listp-of-point-to-octets-e1
  (implies (g1-pointp x)
           (true-listp (point-to-octets-e1 x)))
  :hints (("Goal" :use unsigned-byte-listp-of-point-to-octets-e1
           :in-theory (disable unsigned-byte-listp-of-point-to-octets-e1))))

;; A.2.2 in_g1(P): every element of P is a point of G1.
(defun in-g1 (p)
  (if (endp p)
      t
    (and (g1-pointp (car p))
         (in-g1 (cdr p)))))

;; A.2.2 nonidentity(P): no element of P is Identity_G1.
(defun nonidentity (p)
  (if (endp p)
      t
    (and (not (equal (car p) (identity-g1)))
         (nonidentity (cdr p)))))

(defthm in-g1-of-append
  (equal (in-g1 (append x y))
         (and (in-g1 x) (in-g1 y))))

(defthm nonidentity-of-append
  (equal (nonidentity (append x y))
         (and (nonidentity x) (nonidentity y))))

;; A.6.2.4.7 decode_G1(octets, allow_identity). NIL is INVALID. octets_to_point_E1's INVALID
;; is tested as NIL here and as :INVALID in mm/core.lisp (mm-decode-g1); neither is a point of
;; G1, and the subgroup test (g1-pointp, which is subgroup_check_G1(X) == VALID in the curve
;; model) rejects every value that is not one.
(defun decode-g1 (octets allow-identity)
  (if (not (equal (len octets) *p-len*))
      nil
    (let ((x (octets-to-point-e1 octets)))
      (cond ((null x) nil)                              ; X is INVALID
            ((not (g1-pointp x)) nil)                   ; subgroup_check_G1(X) != VALID
            ((and (not allow-identity)
                  (equal x (identity-g1)))
             nil)
            ((not (equal (point-to-octets-e1 x) octets)) nil)
            (t x)))))

(defthm decode-g1-sound
  (implies (decode-g1 octets allow-identity)
           (and (g1-pointp (decode-g1 octets allow-identity))
                (equal (point-to-octets-e1 (decode-g1 octets allow-identity)) octets)
                (implies (not allow-identity)
                         (not (equal (decode-g1 octets allow-identity) (identity-g1)))))))

(defthm decode-g1-of-point-to-octets-e1
  (implies (and (g1-pointp x)
                (or allow-identity
                    (not (equal x (identity-g1)))))
           (equal (decode-g1 (point-to-octets-e1 x) allow-identity)
                  x)))

(in-theory (disable decode-g1))

;; ---------------------------------------------------------------------------------------------
;; serialize (A.6.2.4.2)
;;
;; The input is a vector of elements "each typed by its field definition". A field is
;; modelled as a pair (type . value), type :G1 (a point of G1), :SCALAR (a scalar field) or
;; :U64 (an unsigned-integer field). The text dispatches on "el is a point of G1" (a
;; property of the value) for points and on the field definition for integers; here every
;; branch is selected by the field type and a :G1 field whose value is not a point of G1 is
;; INVALID, the text's final ELSE. G2 points are omitted: no call of serialize that these
;; books model passes one.

;; The element step of serialize: el_octs, or :INVALID.
(defun serialize-element (type el)
  (case type
    (:g1 (if (g1-pointp el) (point-to-octets-e1 el) :invalid))
    (:scalar (if (canonical-scalar el) (i2osp el *s-len*) :invalid))
    ;; "an unsigned-integer field": a natural; INVALID if el > 2^64 - 1.
    (:u64 (if (and (natp el) (<= el *u64-max*)) (i2osp el 8) :invalid))
    (otherwise :invalid)))

;; A concatenation is never INVALID unless its second part is and its first is empty.
(defthm equal-of-append-and-invalid
  (equal (equal (append a b) :invalid)
         (and (atom a) (equal b :invalid))))

(defthm consp-of-i2osp
  (implies (posp n)
           (consp (i2osp x n)))
  :hints (("Goal" :use len-of-i2osp :in-theory (disable len-of-i2osp))))

(defthm consp-of-point-to-octets-e1
  (implies (g1-pointp x)
           (consp (point-to-octets-e1 x)))
  :hints (("Goal" :use len-of-point-to-octets-e1
           :in-theory (disable len-of-point-to-octets-e1))))

;; A.6.2.4.2 serialize(input_array).
(defun serialize (input-array)
  (if (endp input-array)
      nil
    (let ((el-octs (serialize-element (car (car input-array)) (cdr (car input-array)))))
      (if (equal el-octs :invalid)
          :invalid
        (let ((rest (serialize (cdr input-array))))
          (if (equal rest :invalid)
              :invalid
            (append el-octs rest)))))))

;; The fields of a vector whose elements share one field definition, e.g. serialize(m_hats)
;; types every element of m_hats as a scalar.
(defun typed (type xs)
  (if (endp xs)
      nil
    (cons (cons type (car xs))
          (typed type (cdr xs)))))

(defthm serialize-of-append
  (equal (serialize (append a b))
         (if (or (equal (serialize a) :invalid)
                 (equal (serialize b) :invalid))
             :invalid
           (append (serialize a) (serialize b)))))

(defthm unsigned-byte-listp-of-serialize
  (implies (not (equal (serialize x) :invalid))
           (acl2::unsigned-byte-listp 8 (serialize x))))

(defthm true-listp-of-serialize
  (implies (not (equal (serialize x) :invalid))
           (true-listp (serialize x))))

(defthm serialize-of-typed-scalar-valid
  (iff (equal (serialize (typed :scalar xs)) :invalid)
       (not (valid-scalars xs))))

(defthm serialize-of-typed-g1-valid
  (iff (equal (serialize (typed :g1 xs)) :invalid)
       (not (in-g1 xs))))

(defthm len-of-serialize-typed-scalar
  (implies (valid-scalars xs)
           (equal (len (serialize (typed :scalar xs)))
                  (* *s-len* (len xs)))))

(defthm len-of-serialize-typed-g1
  (implies (in-g1 xs)
           (equal (len (serialize (typed :g1 xs)))
                  (* *p-len* (len xs)))))

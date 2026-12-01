; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; PM-1: seed attribute encoding, request parameters, scope values and setup of the pseudonym
; plugin "pseudonym/1" (Annex A clauses A.7.4.2, A.7.4.3 and A.7.4.7; model.lisp).
;
; Statements:
;  (a) encode_pseudonym_params / decode_pseudonym_params round-trip strictly on octet strings
;      (pm-1-decode-encode-params, pm-1-encode-decode-params, pm-1-decode-params-injective);
;  (b) NymSeedEncode accepts exactly 32*k-octet encodings of k canonical nonzero scalars
;      (1 <= k <= 64, bits = 255), round-trips with pm-scalars-to-octets, and every returned
;      scalar fits in 255 bits (< 2^255 since r < 2^255)
;      (pm-1-nym-seed-encode-shape, pm-1-nym-seed-encode-of-octets,
;       pm-1-nym-seed-encode-roundtrip, pm-1-nonzero-scalars-fit-255);
;  (c) pseudonym_scope derives one nonidentity G1 point and one canonical scalar (which may be zero);
;  (d) pseudonym_setup and PseudonymCheckRequest characterizations
;      (pm-1-setup-shape, pm-1-check-request-exact).

(in-package "ETSI-CD")

(include-book "model")
(include-book "../envelope/codec")

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

(defun pm-scalars-fit-p (xs bits)
  (if (endp xs)
      t
    (and (natp (car xs))
         (< (car xs) (expt 2 bits))
         (pm-scalars-fit-p (cdr xs) bits))))

;; ---------------------------------------------------------------------------------------------
;; Local octet / reader lemmas

(local
 (defthm pm-os2ip-of-i2osp
   (implies (and (natp n) (natp x) (< x (expt 2 (* 8 n))))
            (equal (mm-os2ip (mm-i2osp x n)) x))
   :hints (("Goal" :in-theory (enable unsigned-byte-p mm-os2ip mm-i2osp)))))

(local
 (defthm pm-i2osp-of-os2ip
   (implies (and (mm-octetsp x) (equal n (len x)))
            (equal (mm-i2osp (mm-os2ip x) n) x))
   :hints (("Goal" :in-theory (enable mm-os2ip mm-i2osp mm-octetsp)))))

(local
 (defthm pm-read-append
   (implies (and (true-listp a) (equal (len a) n))
            (equal (a7-read n (append a b)) (mv a b)))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm pm-read-all
   (implies (and (true-listp a) (equal (len a) n))
            (equal (a7-read n a) (mv a nil)))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm pm-read-octetsp
   (implies (and (mm-octetsp rest)
                 (not (eq (mv-nth 0 (a7-read n rest)) :invalid)))
            (and (mm-octetsp (mv-nth 0 (a7-read n rest)))
                 (mm-octetsp (mv-nth 1 (a7-read n rest)))
                 (equal (len (mv-nth 0 (a7-read n rest))) (nfix n))
                 (equal (append (mv-nth 0 (a7-read n rest))
                                (mv-nth 1 (a7-read n rest)))
                        rest)))
   :hints (("Goal" :in-theory (enable a7-read mm-octetsp)))))

(local
 (defthm pm-len-i2osp
   (implies (natp n)
            (equal (len (mm-i2osp x n)) n))
   :hints (("Goal" :in-theory (enable mm-i2osp)))))

(local
 (defthm pm-octetsp-i2osp
   (implies (natp n)
            (mm-octetsp (mm-i2osp x n)))
   :hints (("Goal" :in-theory (enable mm-i2osp mm-octetsp)))))

(local
 (defthm pm-read-var8-of-var8-append
   (implies (and (true-listp x)
                 (<= (len x) max)
                 (<= max 255))
            (equal (a7-read-var8 max (append (a7-var8 x) rest))
                   (mv x rest)))
   :hints (("Goal" :in-theory (enable a7-read-var8 a7-read-var a7-read-uint a7-var8 a7-u8 a7-uint
                                      a7-cat-list a7-read)))))

(local
 (defthm pm-read-var8-of-var8
   (implies (and (true-listp x)
                 (<= (len x) max)
                 (<= max 255))
            (equal (a7-read-var8 max (a7-var8 x))
                   (mv x nil)))
   :hints (("Goal" :use (:instance pm-read-var8-of-var8-append (rest nil))
            :in-theory (disable pm-read-var8-of-var8-append)))))

(local
 (defthm pm-read-var8-reconstruct
   (implies (and (mm-octetsp rest)
                 (natp max)
                 (<= max 255)
                 (not (eq (mv-nth 0 (a7-read-var8 max rest)) :invalid)))
            (let ((val (mv-nth 0 (a7-read-var8 max rest)))
                  (rem (mv-nth 1 (a7-read-var8 max rest))))
              (and (mm-octetsp val)
                   (mm-octetsp rem)
                   (<= (len val) max)
                   (equal (append (a7-var8 val) rem) rest))))
   :hints (("Goal" :in-theory (e/d (a7-read-var8 a7-read-var a7-read-uint a7-var8 a7-u8 a7-uint
                                        a7-cat-list)
                                       (acl2::nthcdr-of-cdr))))))

;; ---------------------------------------------------------------------------------------------
;; (a) Request parameter encoding & decoding

(defthm pm-1-decode-encode-params
  (implies (and (equal config-id *pm-config-known-offender*)
                (mm-octetsp verifier-input)
                (<= 1 (len verifier-input))
                (<= (len verifier-input) *pm-max-verifier-input*))
           (equal (pm-decode-params (pm-encode-params config-id verifier-input))
                  (list config-id verifier-input)))
  :hints (("Goal" :in-theory (enable pm-decode-params pm-encode-params a7-cat-list a7-at-end))))

(defthm pm-1-encode-decode-params
  (implies (and (mm-octetsp params)
                (not (eq (pm-decode-params params) :invalid)))
           (let ((d (pm-decode-params params)))
             (and (equal (nth 0 d) *pm-config-known-offender*)
                  (mm-octetsp (nth 1 d))
                  (<= 1 (len (nth 1 d)))
                  (<= (len (nth 1 d)) *pm-max-verifier-input*)
                  (equal (pm-encode-params (nth 0 d) (nth 1 d)) params))))
  :hints (("Goal"
           :use ((:instance pm-read-var8-reconstruct (max 255) (rest params))
                 (:instance pm-read-var8-reconstruct
                            (max *pm-max-verifier-input*)
                            (rest (mv-nth 1 (a7-read-var8 255 params)))))
           :in-theory (e/d (pm-decode-params pm-encode-params a7-cat-list a7-at-end)
                           (a7-read-var8 pm-read-var8-reconstruct)))))

(defthm pm-1-decode-params-injective
  (implies (and (mm-octetsp p1)
                (mm-octetsp p2)
                (not (eq (pm-decode-params p1) :invalid))
                (equal (pm-decode-params p1) (pm-decode-params p2)))
           (equal p1 p2))
  :rule-classes nil
  :hints (("Goal" :use ((:instance pm-1-encode-decode-params (params p1))
                        (:instance pm-1-encode-decode-params (params p2)))
           :in-theory (disable pm-1-encode-decode-params pm-decode-params pm-encode-params))))

;; ---------------------------------------------------------------------------------------------
;; (b) NymSeedEncode

(defthm pm-1-nonzero-scalars-fit-255
  (implies (pm-nonzero-scalars-p xs)
           (pm-scalars-fit-p xs 255))
  :hints (("Goal" :in-theory (enable mm-canonical-scalar))))

(local
 (defthm pm-decode-seeds-shape
   (implies (and (natp k)
                 (not (eq (pm-decode-seeds k rest) :invalid)))
            (and (true-listp (pm-decode-seeds k rest))
                 (equal (len (pm-decode-seeds k rest)) k)
                 (pm-nonzero-scalars-p (pm-decode-seeds k rest))
                 (mm-valid-scalars (pm-decode-seeds k rest))))
   :hints (("Goal" :induct (pm-decode-seeds k rest)))))

(defthm pm-1-nym-seed-encode-shape
  (implies (not (eq (pm-nym-seed-encode spec input) :invalid))
           (let ((k (a7-spec-count spec))
                 (xs (pm-nym-seed-encode spec input)))
             (and (natp k)
                  (<= 1 k)
                  (<= k *pm-max-seed-count*)
                  (equal (a7-spec-bits spec) 255)
                  (equal (len input) (* *mm-s-len* k))
                  (true-listp xs)
                  (equal (len xs) k)
                  (pm-nonzero-scalars-p xs)
                  (mm-valid-scalars xs)
                  (pm-scalars-fit-p xs 255))))
  :hints (("Goal" :in-theory (enable pm-nym-seed-encode))))

(local
 (defthm pm-len-scalars-to-octets
   (equal (len (pm-scalars-to-octets xs))
          (* *mm-s-len* (len xs)))))

(local
 (defthm pm-octetsp-scalars-to-octets
   (mm-octetsp (pm-scalars-to-octets xs))
   :hints (("Goal" :in-theory (disable mm-octetsp)))))

(local
 (defthm pm-decode-seeds-of-scalars-to-octets-append
   (implies (pm-nonzero-scalars-p xs)
            (equal (pm-decode-seeds (len xs) (append (pm-scalars-to-octets xs) tail))
                   (true-list-fix xs)))
   :hints (("Goal" :induct (pm-scalars-to-octets xs)
            :in-theory (enable mm-canonical-scalar)))))

(defthm pm-1-nym-seed-encode-of-octets
  (implies (and (equal (a7-spec-count spec) (len seeds))
                (<= 1 (len seeds))
                (<= (len seeds) *pm-max-seed-count*)
                (equal (a7-spec-bits spec) 255)
                (true-listp seeds)
                (pm-nonzero-scalars-p seeds))
           (equal (pm-nym-seed-encode spec (pm-scalars-to-octets seeds))
                  seeds))
  :hints (("Goal" :use (:instance pm-decode-seeds-of-scalars-to-octets-append
                                  (xs seeds) (tail nil))
           :in-theory (disable pm-decode-seeds-of-scalars-to-octets-append))))

(local
 (defthm pm-scalars-to-octets-of-decode-seeds
   (implies (and (natp k)
                 (mm-octetsp rest)
                 (equal (len rest) (* *mm-s-len* k))
                 (not (eq (pm-decode-seeds k rest) :invalid)))
            (equal (pm-scalars-to-octets (pm-decode-seeds k rest))
                   rest))
   :hints (("Goal" :induct (pm-decode-seeds k rest)))))

(defthm pm-1-nym-seed-encode-roundtrip
  (implies (and (mm-octetsp input)
                (not (eq (pm-nym-seed-encode spec input) :invalid)))
           (equal (pm-scalars-to-octets (pm-nym-seed-encode spec input))
                  input))
  :hints (("Goal" :in-theory (enable pm-nym-seed-encode))))

;; ---------------------------------------------------------------------------------------------
;; (c) One scope point and one scope scalar

(defthm pm-1-scope-shape
  (implies (not (eq (pm-pseudonym-scope params) :invalid))
           (let* ((scope (pm-pseudonym-scope params))
                  (op (car scope))
                  (z (cadr scope)))
             (and (equal scope
                         (list (mm-hash-to-curve-g1 params *pm-nym-api-id*)
                               (mm-hash-to-scalar params *pm-dst-z*)))
                  (mm-g1p op)
                  (not (equal op (mm-g1-identity)))
                  (mm-canonical-scalar z))))
  :hints (("Goal" :in-theory (e/d (pm-pseudonym-scope mm-canonical-scalar)
                                 (mm-hash-to-scalar)))))

(defthm pm-poly-eval-canonical
  (mm-canonical-scalar (pm-poly-eval xs z))
  :hints (("Goal" :induct (pm-poly-eval xs z)
           :in-theory (enable mm-canonical-scalar))))

(defthm pm-poly-eval-is-integer
  (integerp (pm-poly-eval xs z))
  :rule-classes :type-prescription
  :hints (("Goal" :use pm-poly-eval-canonical
           :in-theory (e/d (mm-canonical-scalar) (pm-poly-eval)))))

(defthm pm-1-poly-eval-at-zero
  (equal (pm-poly-eval xs 0)
         (if (endp xs) 0 (mod (ifix (car xs)) *mm-r*)))
  :hints (("Goal" :expand ((pm-poly-eval xs 0))
           :in-theory (e/d (mm-canonical-scalar) (pm-poly-eval)))))

(in-theory (disable pm-poly-eval pm-polynomial-point pm-pseudonym-scope))

;; ---------------------------------------------------------------------------------------------
;; (d) pseudonym_setup and PseudonymCheckRequest

(defthm pm-1-setup-shape
  (implies (not (eq (pm-pseudonym-setup attribute params) :invalid))
           (let* ((s (pm-pseudonym-setup attribute params))
                  (cfg (nth 0 s))
                  (vid (nth 1 s))
                  (k (nth 2 s))
                  (op (nth 3 s))
                  (z (nth 4 s)))
             (and (eq (a7-attr-kind attribute) :scalars)
                  (equal (a7-attr-type-id attribute) *pm-type-nym-seed*)
                  (equal (a7-attr-bits attribute) 255)
                  (natp k)
                  (<= 1 k)
                  (<= k *pm-max-seed-count*)
                  (equal k (a7-attr-count attribute))
                  (equal cfg *pm-config-known-offender*)
                  (equal (pm-decode-params params) (list cfg vid))
                  (equal op (car (pm-pseudonym-scope params)))
                  (equal z (cadr (pm-pseudonym-scope params)))
                  (mm-g1p op)
                  (not (equal op (mm-g1-identity)))
                  (mm-canonical-scalar z))))
  :hints (("Goal" :use pm-1-scope-shape
           :in-theory (e/d (pm-pseudonym-setup a7-scalars-spec
                            a7-spec-type-id a7-spec-count a7-spec-bits)
                           (pm-pseudonym-scope pm-1-scope-shape)))))

(defthm pm-1-check-request-exact
  (equal (eq (pm-check-request attribute params own-id) :valid)
         (and (not (eq (pm-pseudonym-setup attribute params) :invalid))
              (or (eq own-id :none)
                  (equal (nth 1 (pm-pseudonym-setup attribute params)) own-id))))
  :hints (("Goal" :in-theory (enable pm-check-request))))

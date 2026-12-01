; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; PM-6: pseudonym proof encoding of Annex A clause A.7.4.5 and strict parsing of A.7.4.7
; (pm-proof-to-octets, pm-parse-proof; model.lisp); RP-6 and CD-5 analogue.
;
; Statements:
;  (a) for every valid tuple (k, nym, c, zm, zs) (pm-tuple-p), pm-proof-to-octets has exact
;      length 84 + 64k and pm-parse-proof recovers (point_to_octets_E1(nym), nym, c, zm, zs)
;      (pm-6-proof-length, pm-6-parse-encode);
;  (b) for every octet string x that pm-parse-proof accepts with k seeds, the parsed tuple
;      satisfies pm-tuple-p, nym-oct = point_to_octets_E1(nym), and re-encoding returns x
;      (pm-6-encode-parse, pm-6-parse-injective).

(in-package "ETSI-CD")

(include-book "params")

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

(defun pm-tuple-p (k nym c zm zs)
  (and (natp k)
       (mm-g1p nym)
       (not (equal nym (mm-g1-identity)))
       (mm-canonical-scalar c)
       (true-listp zm)
       (mm-valid-scalars zm)
       (equal (len zm) k)
       (true-listp zs)
       (mm-valid-scalars zs)
       (equal (len zs) k)))

;; ---------------------------------------------------------------------------------------------
;; Local helpers for scalars and G1 decoding

(local
 (defthm pm-enc-os2ip-of-i2osp-scalar
   (implies (mm-canonical-scalar x)
            (equal (mm-os2ip (mm-i2osp x *mm-s-len*)) x))
   :hints (("Goal" :in-theory (enable mm-canonical-scalar unsigned-byte-p mm-os2ip mm-i2osp)))))

(local
 (defthm pm-enc-i2osp-of-os2ip
   (implies (and (mm-octetsp x) (equal (len x) *mm-s-len*))
            (equal (mm-i2osp (mm-os2ip x) *mm-s-len*) x))
   :hints (("Goal" :in-theory (enable mm-os2ip mm-i2osp mm-octetsp)))))

(local
 (defthm pm-enc-len-i2osp
   (equal (len (mm-i2osp x *mm-s-len*)) *mm-s-len*)
   :hints (("Goal" :in-theory (enable mm-i2osp)))))

(local
 (defthm pm-enc-octetsp-i2osp
   (mm-octetsp (mm-i2osp x *mm-s-len*))
   :hints (("Goal" :in-theory (enable mm-i2osp mm-octetsp)))))

(local
 (defthm pm-enc-len-scalars-to-octets
   (equal (len (pm-scalars-to-octets xs))
          (* *mm-s-len* (len xs)))))

(local
 (defthm pm-enc-octetsp-scalars-to-octets
   (mm-octetsp (pm-scalars-to-octets xs))
   :hints (("Goal" :in-theory (disable mm-octetsp)))))

(local
 (defthm pm-enc-read-append
   (implies (and (true-listp a) (equal (len a) n))
            (equal (a7-read n (append a b)) (mv a b)))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm pm-enc-read-octetsp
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
 (defthm pm-enc-read-scalars-of-append
   (implies (and (true-listp xs)
                 (mm-valid-scalars xs))
            (equal (pm-read-scalars (len xs) (append (pm-scalars-to-octets xs) tail))
                   (list xs tail)))
   :hints (("Goal" :induct (pm-scalars-to-octets xs)))))

(local
 (defthm pm-enc-read-scalars-reconstruct
   (implies (and (natp k)
                 (mm-octetsp rest)
                 (not (eq (pm-read-scalars k rest) :invalid)))
            (let ((xs (car (pm-read-scalars k rest)))
                  (rem (cadr (pm-read-scalars k rest))))
              (and (true-listp xs)
                   (mm-valid-scalars xs)
                   (equal (len xs) k)
                   (mm-octetsp rem)
                   (equal (append (pm-scalars-to-octets xs) rem) rest))))
   :hints (("Goal" :induct (pm-read-scalars k rest)))))

(local
 (defthm pm-enc-decode-g1-of-encode
   (implies (and (mm-g1p pt)
                 (not (equal pt (mm-g1-identity))))
            (equal (mm-decode-g1 (mm-point-to-octets-e1 pt) nil) pt))
   :hints (("Goal" :in-theory (enable mm-decode-g1 curve-g1-decode-encode curve-g1-subgroup-check curve-g1p-not-invalid)))))

(local
 (defthm pm-enc-decode-g1-valid
   (implies (not (eq (mm-decode-g1 octs nil) :invalid))
            (let ((pt (mm-decode-g1 octs nil)))
              (and (mm-g1p pt)
                   (not (equal pt (mm-g1-identity)))
                   (equal (mm-point-to-octets-e1 pt) octs))))
   :hints (("Goal" :in-theory (enable mm-decode-g1 curve-g1-subgroup-check)))))

;; ---------------------------------------------------------------------------------------------
(local
 (defthm pm-enc-read-4-list*
   (equal (a7-read 4 (list* a b c d rest))
          (mv (list a b c d) rest))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local (in-theory (disable mm-decode-g1 a7-read mm-octetsp)))

;; (a) Length and parse(encode)

(defthm pm-6-proof-length
  (implies (pm-tuple-p k nym c zm zs)
           (and (mm-octetsp (pm-proof-to-octets nym c zm zs))
                (equal (len (pm-proof-to-octets nym c zm zs))
                       (pm-proof-length k))
                (equal (len (pm-proof-to-octets nym c zm zs))
                       (+ 84 (* 64 k)))))
  :hints (("Goal" :in-theory (enable pm-proof-to-octets pm-proof-length))))

(defthm pm-6-parse-encode
  (implies (pm-tuple-p k nym c zm zs)
           (equal (pm-parse-proof (pm-proof-to-octets nym c zm zs) k)
                  (list (mm-point-to-octets-e1 nym) nym c zm zs)))
  :hints (("Goal" :in-theory (enable pm-parse-proof pm-proof-to-octets pm-proof-length a7-at-end)
           :use ((:instance pm-enc-read-scalars-of-append
                            (xs zm) (tail (pm-scalars-to-octets zs)))
                 (:instance pm-enc-read-scalars-of-append
                            (xs zs) (tail nil))))))

;; ---------------------------------------------------------------------------------------------
;; (b) encode(parse) and injectivity

(defthm pm-6-encode-parse
  (implies (and (natp k)
                (mm-octetsp x)
                (not (eq (pm-parse-proof x k) :invalid)))
           (let* ((p (pm-parse-proof x k))
                  (nym-oct (nth 0 p))
                  (nym (nth 1 p))
                  (c (nth 2 p))
                  (zm (nth 3 p))
                  (zs (nth 4 p)))
             (and (pm-tuple-p k nym c zm zs)
                  (equal nym-oct (mm-point-to-octets-e1 nym))
                  (equal (len x) (pm-proof-length k))
                  (equal (pm-proof-to-octets nym c zm zs) x))))
  :hints (("Goal"
           :use ((:instance pm-enc-read-octetsp (n 4) (rest x))
                 (:instance pm-enc-read-octetsp (n *mm-p-len*)
                            (rest (mv-nth 1 (a7-read 4 x))))
                 (:instance pm-enc-read-octetsp (n *mm-s-len*)
                            (rest (mv-nth 1 (a7-read *mm-p-len* (mv-nth 1 (a7-read 4 x))))))
                 (:instance pm-enc-read-scalars-reconstruct
                            (k k)
                            (rest (mv-nth 1 (a7-read *mm-s-len*
                                                     (mv-nth 1 (a7-read *mm-p-len*
                                                                        (mv-nth 1 (a7-read 4 x))))))))
                 (:instance pm-enc-read-scalars-reconstruct
                            (k k)
                            (rest (cadr (pm-read-scalars
                                         k
                                         (mv-nth 1 (a7-read *mm-s-len*
                                                            (mv-nth 1 (a7-read *mm-p-len*
                                                                               (mv-nth 1 (a7-read 4 x)))))))))))
           :in-theory (e/d (pm-parse-proof pm-proof-to-octets a7-at-end)
                           (pm-read-scalars pm-enc-read-octetsp pm-enc-read-scalars-reconstruct)))))

(defthm pm-6-parse-injective
  (implies (and (natp k)
                (mm-octetsp x1)
                (mm-octetsp x2)
                (not (eq (pm-parse-proof x1 k) :invalid))
                (equal (pm-parse-proof x1 k) (pm-parse-proof x2 k)))
           (equal x1 x2))
  :rule-classes nil
  :hints (("Goal" :use ((:instance pm-6-encode-parse (x x1))
                        (:instance pm-6-encode-parse (x x2)))
           :in-theory (disable pm-6-encode-parse pm-parse-proof pm-proof-to-octets))))

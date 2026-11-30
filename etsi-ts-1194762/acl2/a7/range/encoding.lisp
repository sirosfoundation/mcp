; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; RP-6: the range proof encoding of Annex A clause A.7.3.6 and the parse
; of A.7.3.4 (rp-proof-to-octets, rp-parse-proof; acl2/a7/range/model.lisp); CD-5's analogue.
;
; In words: "The range proof encoding round-trips, has length 36 + 144k, and every
; accepted string is the encoding of the proof it parses to."
;
; Statement:
;  (a) for every k >= 1, canonical c, k points D_i of G1 (the identity allowed) and k triples of
;      canonical scalars z: the parse of rp-proof-to-octets(c, D, z) with k digits is (c, D, z),
;      and its length is 36 + 144k                                      rp-6-parse-encode;
;  (b) for every octet string x that the parse accepts with k digits, re-encoding the result
;      gives x                                                          rp-6-encode-parse;
;      so the parse is injective                                        rp-6-parse-injective,
;      and accepts exactly the encodings of valid tuples                rp-6-parse-valid-tuple
;      (with (a));
;  (c) range_proof_gen's output is rp-proof-to-octets of its tuple, with k(n) digits
;                                                                       rp-6-gen-encoding;
;      and, for an integer s (a scalar, A.7.3.3's input), the tuple is one of (a), so the parse
;      of the output returns it                                         rp-6-gen-parse.
; Statement helpers: rp-triple-p, rp-triples-p (true lists of three
; canonical scalars), rp-tuple-p (the hypotheses of (a)), rp-gen-tuple (the tuple (c, D, z)
; that range_proof_gen computes, its locals in its order). Hypotheses: G-1's encoding
; constraints only (octets_to_point_E1 inverts point_to_octets_E1 on points; decode_G1's
; re-encoding check). Assumptions: none.

(in-package "ETSI-CD")

(include-book "bases")
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

;; A response triple (z_b, z_s, z_t): a true list of three canonical scalars.
(defun rp-triple-p (z)
  (and (true-listp z)
       (equal (len z) 3)
       (mm-valid-scalars z)))

;; A vector of response triples.
(defun rp-triples-p (zs)
  (if (atom zs)
      (null zs)
    (and (rp-triple-p (car zs))
         (rp-triples-p (cdr zs)))))

;; The tuples (c, D, z) of (a): c canonical, k points of G1 (identity allowed), k triples.
(defun rp-tuple-p (k c ds zs)
  (and (natp k)
       (mm-canonical-scalar c)
       (true-listp ds)
       (mm-in-g1 ds)
       (equal (len ds) k)
       (rp-triples-p zs)
       (equal (len zs) k)))

;; The tuple (c, digit_commitments, responses) that range_proof_gen(n, v, s, binding)
;; (A.7.3.3; rp-range-proof-gen) computes, with its locals in its order; meaningful when
;; range_proof_gen returns a proof.
(defun rp-gen-tuple (inst n v s binding rng)
  (let* ((digits (rp-range-digits v n))
         (bases (rp-range-bases n))
         (k (len bases))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 commitment-gens))
         (y1 (nth 1 commitment-gens))
         (digit-rands (rp-digit-rands bases s rng))
         (ds (rp-digit-commitments digits digit-rands y0 y1))
         (masks (rp-masks k (nthcdr (- k 1) rng)))
         (a-points (rp-a-points masks y0 y1))
         (b-points (rp-b-points ds masks y1))
         (c (rp-range-challenge inst binding ds a-points b-points)))
    (list c ds (rp-responses c digits digit-rands masks))))

;; ---------------------------------------------------------------------------------------------
;; Octets: I2OSP, OS2IP, read, decode_G1

(local
 (defthm rp-os2ip-of-i2osp
   (implies (and (natp n) (natp x) (< x (expt 2 (* 8 n))))
            (equal (mm-os2ip (mm-i2osp x n)) x))
   :hints (("Goal" :in-theory (enable unsigned-byte-p mm-os2ip mm-i2osp)))))

(local
 (defthm rp-os2ip-of-i2osp-scalar
   (implies (mm-canonical-scalar x)
            (equal (mm-os2ip (mm-i2osp x 32)) x))
   :hints (("Goal" :use (:instance rp-os2ip-of-i2osp (n 32))
            :in-theory (disable rp-os2ip-of-i2osp)))))

(local
 (defthm rp-i2osp-of-os2ip
   (implies (and (mm-octetsp x) (equal n (len x)))
            (equal (mm-i2osp (mm-os2ip x) n) x))
   :hints (("Goal" :in-theory (enable mm-os2ip mm-i2osp)))))

(local (in-theory (disable mm-i2osp mm-os2ip)))

(local
 (defthm rp-true-listp-when-octetsp
   (implies (mm-octetsp x) (true-listp x))
   :rule-classes :forward-chaining))

(local
 (defthm rp-read-of-append
   (implies (and (true-listp a) (equal (len a) n))
            (equal (a7-read n (append a b)) (mv a b)))))

(local
 (defthm rp-read-4-of-conses
   (equal (a7-read 4 (cons a (cons b (cons c (cons d y)))))
          (mv (list a b c d) y))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm rp-len-pos-when-consp
   (implies (consp x) (< 0 (len x)))
   :rule-classes :linear))

(local
 (defthm rp-append-take-nthcdr
   (implies (and (natp n) (<= n (len x)))
            (equal (append (take n x) (nthcdr n x)) x))))

(local
 (defthm rp-octetsp-of-append
   (equal (mm-octetsp (append a b))
          (and (mm-octetsp (true-list-fix a)) (mm-octetsp b)))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm rp-octetsp-of-take
   (implies (and (mm-octetsp x) (<= (nfix n) (len x)))
            (mm-octetsp (take n x)))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm rp-octetsp-of-nthcdr
   (implies (mm-octetsp x)
            (mm-octetsp (nthcdr n x)))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm rp-octetsp-of-i2osp
   (mm-octetsp (mm-i2osp x n))))

(local
 (defthm rp-true-listp-of-i2osp
   (true-listp (mm-i2osp x n))
   :hints (("Goal" :use rp-octetsp-of-i2osp :in-theory (e/d (mm-octetsp) (rp-octetsp-of-i2osp))))))

(local
 (defthm rp-octetsp-of-point-to-octets
   (mm-octetsp (mm-point-to-octets-e1 p))
   :hints (("Goal" :in-theory (enable mm-octetsp curve-g1-encode-octets)))))

(local
 (defthm rp-true-listp-of-point-to-octets
   (true-listp (mm-point-to-octets-e1 p))
   :hints (("Goal" :use rp-octetsp-of-point-to-octets
            :in-theory (e/d (mm-octetsp) (rp-octetsp-of-point-to-octets))))))

(local
 (defthm rp-len-of-point-to-octets
   (equal (len (mm-point-to-octets-e1 p)) 48)
   :hints (("Goal" :in-theory (enable curve-g1-encode-len)))))

;; decode_G1(point_to_octets_E1(P), TRUE) = P for a point P of G1.
(local
 (defthm rp-decode-g1-of-encode
   (implies (mm-g1p p)
            (equal (mm-decode-g1 (mm-point-to-octets-e1 p) t) p))
   :hints (("Goal" :in-theory (enable mm-decode-g1 curve-g1-decode-encode
                                      curve-g1-subgroup-check curve-g1p-not-invalid)))))

;; What decode_G1 accepts is a point of G1 whose encoding is the input.
(local
 (defthm rp-decode-g1-sound
   (implies (not (equal (mm-decode-g1 x t) :invalid))
            (and (mm-g1p (mm-decode-g1 x t))
                 (equal (mm-point-to-octets-e1 (mm-decode-g1 x t)) x)))
   :hints (("Goal" :in-theory (enable mm-decode-g1 curve-g1-subgroup-check)))))

(local (in-theory (disable mm-decode-g1 a7-read mm-octetsp)))

;; Inductions that take one element off a list and decrement a count.
(local
 (defun rp-ind-list-count (xs j)
   (if (endp xs)
       j
     (rp-ind-list-count (cdr xs) (- j 1)))))

(local
 (defun rp-ind-two-lists-count (ds zs k)
   (if (endp ds)
       (list zs k)
     (rp-ind-two-lists-count (cdr ds) (cdr zs) (- k 1)))))

;; ---------------------------------------------------------------------------------------------
;; The scalars of one digit

;; I2OSP(x_0, S) || I2OSP(x_1, S) || ...
(local
 (defun rp-scalars-octets (xs)
   (if (endp xs)
       nil
     (append (mm-i2osp (car xs) 32) (rp-scalars-octets (cdr xs))))))

(local
 (defthm rp-read-scalars-of-encoding
   (implies (and (natp j) (equal (len xs) j) (true-listp xs) (mm-valid-scalars xs))
            (equal (rp-read-scalars j (append (rp-scalars-octets xs) rest))
                   (list xs rest)))
   :hints (("Goal" :induct (rp-ind-list-count xs j)
            :expand ((rp-read-scalars j (append (rp-scalars-octets xs) rest)))))))

(local
 (defthm rp-read-scalars-sound
   (implies (and (mm-octetsp rest)
                 (not (equal (rp-read-scalars j rest) :invalid)))
            (let ((r (rp-read-scalars j rest)))
              (and (true-listp (car r))
                   (equal (len (car r)) (nfix j))
                   (mm-valid-scalars (car r))
                   (mm-octetsp (cadr r))
                   (equal (append (rp-scalars-octets (car r)) (cadr r)) rest))))
   :hints (("Goal" :induct (rp-read-scalars j rest)
            :expand ((rp-read-scalars j rest))
            :in-theory (enable a7-read)))))

;; A triple is a cons whose three entries are integers.
(local
 (defthm rp-triple-p-facts
   (implies (rp-triple-p z)
            (and (consp z)
                 (integerp (car z))
                 (integerp (nth 1 z))
                 (integerp (nth 2 z))))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable mm-canonical-scalar)
            :expand ((len z) (len (cdr z)) (len (cddr z))
                     (mm-valid-scalars z) (mm-valid-scalars (cdr z))
                     (mm-valid-scalars (cddr z)))))))

(local
 (defthm rp-consp-when-triple-p
   (implies (rp-triple-p z) (consp z))))

;; The three I2OSPs of a digit are rp-scalars-octets of its triple.
(local
 (defthm rp-triple-octets
   (implies (rp-triple-p z)
            (equal (append (mm-i2osp (car z) 32)
                           (append (mm-i2osp (nth 1 z) 32)
                                   (append (mm-i2osp (nth 2 z) 32) rest)))
                   (append (rp-scalars-octets z) rest)))
   :hints (("Goal" :expand ((len z) (len (cdr z)) (len (cddr z)) (len (cdddr z))
                            (rp-scalars-octets z) (rp-scalars-octets (cdr z))
                            (rp-scalars-octets (cddr z)) (rp-scalars-octets (cdddr z)))))))

;; ---------------------------------------------------------------------------------------------
;; The digits

;; The encoding of the digits, as range_proof_verify reads it.
(local
 (defun rp-digits-octets (ds zs)
   (if (endp ds)
       nil
     (append (mm-point-to-octets-e1 (car ds))
             (rp-scalars-octets (car zs))
             (rp-digits-octets (cdr ds) (cdr zs))))))

(local
 (defthm rp-digits-to-octets-is-digits-octets
   (implies (and (rp-triples-p zs) (<= (len ds) (len zs)))
            (equal (rp-digits-to-octets ds zs) (rp-digits-octets ds zs)))
   :hints (("Goal" :induct (rp-digits-octets ds zs)
            :in-theory (disable rp-triple-p)))))

(local
 (defthm rp-len-of-scalars-octets
   (equal (len (rp-scalars-octets xs)) (* 32 (len xs)))))

(local
 (defthm rp-len-of-digits-octets
   (implies (and (rp-triples-p zs) (<= (len ds) (len zs)))
            (equal (len (rp-digits-octets ds zs)) (* 144 (len ds))))
   :hints (("Goal" :induct (rp-digits-octets ds zs)))))

(local
 (defthm rp-true-listp-of-scalars-octets
   (true-listp (rp-scalars-octets xs))))

(local
 (defthm rp-true-listp-of-digits-octets
   (true-listp (rp-digits-octets ds zs))))

(local
 (defthm rp-read-digits-of-encoding
   (implies (and (natp k) (equal (len ds) k) (true-listp ds) (mm-in-g1 ds)
                 (rp-triples-p zs) (equal (len zs) k))
            (equal (rp-read-digits k (append (rp-digits-octets ds zs) rest))
                   (list ds zs rest)))
   :hints (("Goal" :induct (rp-ind-two-lists-count ds zs k)
            :expand ((rp-read-digits k (append (rp-digits-octets ds zs) rest)))))))

(local
 (defthm rp-read-digits-of-encoding-nil
   (implies (and (natp k) (equal (len ds) k) (true-listp ds) (mm-in-g1 ds)
                 (rp-triples-p zs) (equal (len zs) k))
            (equal (rp-read-digits k (rp-digits-octets ds zs))
                   (list ds zs nil)))
   :hints (("Goal" :use (:instance rp-read-digits-of-encoding (rest nil))
            :in-theory (disable rp-read-digits-of-encoding)))))

(local
 (defthm rp-read-digits-sound
   (implies (and (mm-octetsp rest)
                 (not (equal (rp-read-digits k rest) :invalid)))
            (let ((r (rp-read-digits k rest)))
              (and (true-listp (car r))
                   (mm-in-g1 (car r))
                   (equal (len (car r)) (nfix k))
                   (rp-triples-p (cadr r))
                   (equal (len (cadr r)) (nfix k))
                   (mm-octetsp (caddr r))
                   (equal (append (rp-digits-octets (car r) (cadr r)) (caddr r)) rest))))
   :hints (("Goal" :induct (rp-read-digits k rest)
            :expand ((rp-read-digits k rest))
            :in-theory (enable a7-read)))))

;; ---------------------------------------------------------------------------------------------
;; (a) parse after encode

(local
 (defthm rp-proof-to-octets-form
   (implies (rp-tuple-p k c ds zs)
            (equal (rp-proof-to-octets c ds zs)
                   (append *rp-magic* (append (mm-i2osp c 32) (rp-digits-octets ds zs)))))
   :hints (("Goal" :in-theory (disable rp-digits-octets)))))

(local (in-theory (disable (:definition rp-read-digits) (:definition rp-read-scalars))))

(defthm rp-6-parse-encode
  (implies (and (posp k)
                (rp-tuple-p k c ds zs))
           (and (equal (rp-parse-proof (rp-proof-to-octets c ds zs) k)
                       (list c ds zs))
                (equal (len (rp-proof-to-octets c ds zs)) (rp-proof-length k))
                (equal (rp-proof-length k) (+ 36 (* 144 k)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable rp-digits-octets))))

;; ---------------------------------------------------------------------------------------------
;; (b) encode after parse

;; The conditions under which the parse accepts, on the octets it reads.
(local
 (defun rp-parse-ok (x k)
   (and (<= 36 (len x))
        (equal (len x) (rp-proof-length k))
        (equal (take 4 x) *rp-magic*)
        (mm-canonical-scalar (mm-os2ip (take 32 (nthcdr 4 x))))
        (not (equal (rp-read-digits k (nthcdr 32 (nthcdr 4 x))) :invalid))
        (not (consp (caddr (rp-read-digits k (nthcdr 32 (nthcdr 4 x)))))))))

(local
 (defthm rp-parse-proof-necessary
   (implies (and (mm-octetsp x)
                 (not (equal (rp-parse-proof x k) :invalid)))
            (rp-parse-ok x k))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (a7-read)
                                   (acl2::open-small-nthcdr acl2::nthcdr-of-nthcdr
                                    acl2::nthcdr-of-cdr))))))

(local
 (defthm rp-parse-proof-value
   (implies (and (mm-octetsp x)
                 (rp-parse-ok x k))
            (equal (rp-parse-proof x k)
                   (list (mm-os2ip (take 32 (nthcdr 4 x)))
                         (car (rp-read-digits k (nthcdr 32 (nthcdr 4 x))))
                         (cadr (rp-read-digits k (nthcdr 32 (nthcdr 4 x)))))))
   :hints (("Goal" :in-theory (e/d (a7-read)
                                   (acl2::open-small-nthcdr acl2::nthcdr-of-nthcdr
                                    acl2::nthcdr-of-cdr))))))

(local
 (defthm rp-split-36
   (implies (and (true-listp x) (<= 36 (len x)))
            (equal (append (take 4 x) (append (take 32 (nthcdr 4 x)) (nthcdr 32 (nthcdr 4 x))))
                   x))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable acl2::open-small-nthcdr acl2::nthcdr-of-nthcdr
                                       acl2::nthcdr-of-cdr)))))

(local
 (defthm rp-parse-ok-reconstruct
   (implies (and (mm-octetsp x)
                 (rp-parse-ok x k))
            (let ((rd (rp-read-digits k (nthcdr 32 (nthcdr 4 x))))
                  (c (mm-os2ip (take 32 (nthcdr 4 x)))))
              (and (rp-tuple-p (nfix k) c (car rd) (cadr rd))
                   (equal (append *rp-magic*
                                  (append (mm-i2osp c 32)
                                          (rp-digits-octets (car rd) (cadr rd))))
                          x))))
   :rule-classes nil
   :hints (("Goal" :use (rp-split-36
                         (:instance rp-read-digits-sound (rest (nthcdr 32 (nthcdr 4 x)))))
            :in-theory (disable rp-read-digits-sound acl2::open-small-nthcdr
                                acl2::nthcdr-of-nthcdr acl2::nthcdr-of-cdr)))))

(local (in-theory (disable rp-parse-ok)))

(local
 (defthm rp-parse-proof-sound
   (implies (and (mm-octetsp x)
                 (not (equal (rp-parse-proof x k) :invalid)))
            (let ((p (rp-parse-proof x k)))
              (and (rp-tuple-p (nfix k) (nth 0 p) (nth 1 p) (nth 2 p))
                   (equal (append *rp-magic*
                                  (append (mm-i2osp (nth 0 p) 32)
                                          (rp-digits-octets (nth 1 p) (nth 2 p))))
                          x))))
   :hints (("Goal" :use (rp-parse-proof-necessary rp-parse-ok-reconstruct)
            :in-theory (disable rp-parse-proof rp-tuple-p rp-digits-octets
                                acl2::open-small-nthcdr acl2::nthcdr-of-nthcdr
                                acl2::nthcdr-of-cdr)))))

(defthm rp-6-encode-parse
  (implies (and (mm-octetsp x)
                (not (equal (rp-parse-proof x k) :invalid)))
           (let ((p (rp-parse-proof x k)))
             (equal (rp-proof-to-octets (nth 0 p) (nth 1 p) (nth 2 p)) x)))
  :rule-classes nil
  :hints (("Goal" :use (rp-parse-proof-sound
                        (:instance rp-proof-to-octets-form
                                   (k (nfix k))
                                   (c (nth 0 (rp-parse-proof x k)))
                                   (ds (nth 1 (rp-parse-proof x k)))
                                   (zs (nth 2 (rp-parse-proof x k)))))
           :in-theory (disable rp-parse-proof-sound rp-proof-to-octets-form rp-tuple-p
                               rp-parse-proof rp-proof-to-octets))))

;; What the parse accepts is a valid tuple with k digits (the hypotheses of (a)).
(defthm rp-6-parse-valid-tuple
  (implies (and (mm-octetsp x)
                (not (equal (rp-parse-proof x k) :invalid)))
           (let ((p (rp-parse-proof x k)))
             (and (equal p (list (nth 0 p) (nth 1 p) (nth 2 p)))
                  (rp-tuple-p (nfix k) (nth 0 p) (nth 1 p) (nth 2 p)))))
  :rule-classes nil
  :hints (("Goal" :use rp-parse-proof-sound
           :in-theory (disable rp-parse-proof-sound rp-tuple-p))))

;; The parse is injective on octet strings.
(local
 (defun rp-reencode (p)
   (rp-proof-to-octets (nth 0 p) (nth 1 p) (nth 2 p))))

(local
 (defthm rp-reencode-of-parse
   (implies (and (mm-octetsp y)
                 (equal q (rp-parse-proof y k))
                 (not (equal q :invalid)))
            (equal (rp-reencode q) y))
   :hints (("Goal" :use (:instance rp-6-encode-parse (x y))
            :in-theory (disable rp-parse-proof rp-proof-to-octets)))))

(defthm rp-6-parse-injective
  (implies (and (mm-octetsp x)
                (mm-octetsp y)
                (not (equal (rp-parse-proof x k) :invalid))
                (equal (rp-parse-proof x k) (rp-parse-proof y k)))
           (equal x y))
  :rule-classes nil
  :hints (("Goal" :use ((:instance rp-reencode-of-parse (y x) (q (rp-parse-proof x k)))
                        (:instance rp-reencode-of-parse (y y) (q (rp-parse-proof x k))))
           :in-theory (theory 'minimal-theory))))

;; ---------------------------------------------------------------------------------------------
;; (c) range_proof_gen

(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

(local
 (defthm rp-canonical-of-mod
   (implies (integerp x)
            (mm-canonical-scalar (mod x *mm-r*)))))

(local (in-theory (disable mm-canonical-scalar)))

(defthm rp-calculate-random-scalars-shape
  (and (true-listp (mm-calculate-random-scalars cnt rng))
       (integer-listp (mm-calculate-random-scalars cnt rng))
       (mm-valid-scalars (mm-calculate-random-scalars cnt rng))
       (equal (len (mm-calculate-random-scalars cnt rng)) (nfix cnt)))
  :hints (("Goal" :in-theory (enable mm-calculate-random-scalars))))

(defthm rp-masks-shape
  (and (rp-triples-p (rp-masks k rng))
       (equal (len (rp-masks k rng)) (nfix k))))

(local
 (defthm rp-integerp-of-mm-inverse
   (integerp (mm-inverse x))
   :rule-classes :type-prescription
   :hints (("Goal" :in-theory (enable mm-inverse)))))

(local
 (defthm rp-integerp-of-rp-partial
   (implies (and (integerp p) (integer-listp bases) (integer-listp rands)
                 (<= (len rands) (len bases)))
            (integerp (rp-partial p bases rands)))))

(local
 (defthm rp-integer-listp-of-append
   (implies (true-listp a)
            (equal (integer-listp (append a b))
                   (and (integer-listp a) (integer-listp b))))))

(defthm rp-digit-rands-shape
  (implies (and (integerp s) (integer-listp bases) (consp bases))
           (and (integer-listp (rp-digit-rands bases s rng))
                (equal (len (rp-digit-rands bases s rng)) (len bases))))
  :hints (("Goal" :use ((:instance rp-integerp-of-rp-partial
                                   (p 0)
                                   (rands (mm-calculate-random-scalars (+ -1 (len bases))
                                                                       rng))))
           :in-theory (disable rp-integerp-of-rp-partial))))

(defthm rp-digit-commitments-shape
  (and (true-listp (rp-digit-commitments digits rands y0 y1))
       (mm-in-g1 (rp-digit-commitments digits rands y0 y1))
       (equal (len (rp-digit-commitments digits rands y0 y1)) (len digits)))
  :hints (("Goal" :in-theory (enable curve-g1p-of-add))))

(local
 (defthm rp-triple-p-of-mods
   (implies (and (integerp a) (integerp b) (integerp d))
            (rp-triple-p (list (mod a *mm-r*) (mod b *mm-r*) (mod d *mm-r*))))))

(defthm rp-responses-shape
  (implies (and (integerp c) (integer-listp digits) (integer-listp rands)
                (rp-triples-p masks)
                (<= (len digits) (len rands)) (<= (len digits) (len masks)))
           (and (rp-triples-p (rp-responses c digits rands masks))
                (equal (len (rp-responses c digits rands masks)) (len digits))))
  :hints (("Goal" :in-theory (disable rp-triple-p)
           :induct (rp-responses c digits rands masks))))

(local
 (defthm rp-len-of-rp-responses
   (equal (len (rp-responses c digits rands masks)) (len digits))))

(defthm rp-range-challenge-canonical
  (implies (not (mm-failp (rp-range-challenge inst binding ds as bs)))
           (and (mm-canonical-scalar (rp-range-challenge inst binding ds as bs))
                (integerp (rp-range-challenge inst binding ds as bs))))
  :hints (("Goal" :in-theory (e/d (mm-canonical-scalar) (rp-challenge-input)))))

(local
 (defthm rp-range-digits-ok-n
   (implies (not (mm-failp (rp-range-digits v n)))
            (and (integerp n) (<= 1 n)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (rp-range-digits rp-range-bases)
                                   ((:definition rp-pow2-bases)
                                    (:definition rp-binary-digits)))))))

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/integer-length" :dir :system))
   (defthm rp-posp-of-integer-length
     (implies (and (integerp n) (<= 1 n))
              (posp (integer-length n))))
   (defthm rp-consp-of-range-bases
     (implies (and (integerp n) (<= 1 n))
              (consp (rp-range-bases n)))
     :hints (("Goal" :use rp-range-bases-shape
              :in-theory (disable rp-range-bases-shape rp-range-bases))))))

(local (in-theory (disable (:e mm-commitment-generators) (:e mm-create-generators))))

(local (in-theory (disable rp-range-challenge rp-digit-rands rp-masks rp-digit-commitments
                           rp-responses rp-a-points rp-b-points rp-proof-to-octets
                           mm-commitment-generators)))

;; The output is the encoding of the tuple, with k(n) digit commitments (points of G1) and
;; k(n) response triples, and a canonical challenge.
(defthm rp-6-gen-encoding
  (let ((proof (rp-range-proof-gen inst n v s binding rng))
        (tp (rp-gen-tuple inst n v s binding rng)))
    (implies (not (mm-failp proof))
             (and (integerp n)
                  (<= 1 n)
                  (equal proof (rp-proof-to-octets (nth 0 tp) (nth 1 tp) (nth 2 tp)))
                  (mm-canonical-scalar (nth 0 tp))
                  (true-listp (nth 1 tp))
                  (mm-in-g1 (nth 1 tp))
                  (equal (len (nth 1 tp)) (integer-length n))
                  (equal (len (nth 2 tp)) (integer-length n)))))
  :rule-classes nil
  :hints (("Goal" :use (:instance rp-range-digits-ok-n)
           :in-theory (disable rp-range-digits rp-range-bases rp-challenge-input))))

;; With s an integer the responses are canonical triples.
(local
 (defthm rp-gen-responses-triples
   (implies (and (not (mm-failp (rp-range-proof-gen inst n v s binding rng)))
                 (integerp s))
            (rp-triples-p (nth 2 (rp-gen-tuple inst n v s binding rng))))
   :hints (("Goal" :use (:instance rp-range-digits-ok-n)
            :in-theory (disable rp-range-digits rp-range-bases rp-challenge-input)))))

;; With s an integer (a scalar, A.7.3.3's input) the tuple is one of (a) and the parse of the
;; output returns it.
(defthm rp-6-gen-parse
  (let ((proof (rp-range-proof-gen inst n v s binding rng))
        (tp (rp-gen-tuple inst n v s binding rng)))
    (implies (and (not (mm-failp proof))
                  (integerp s))
             (and (rp-tuple-p (integer-length n) (nth 0 tp) (nth 1 tp) (nth 2 tp))
                  (equal (rp-parse-proof proof (integer-length n)) tp))))
  :rule-classes nil
  :hints (("Goal" :use (rp-6-gen-encoding
                        rp-gen-responses-triples
                        (:instance rp-6-parse-encode
                                   (k (integer-length n))
                                   (c (nth 0 (rp-gen-tuple inst n v s binding rng)))
                                   (ds (nth 1 (rp-gen-tuple inst n v s binding rng)))
                                   (zs (nth 2 (rp-gen-tuple inst n v s binding rng)))))
           :in-theory (disable rp-range-proof-gen rp-parse-proof
                               rp-gen-tuple rp-proof-to-octets rp-gen-responses-triples))
          (and stable-under-simplificationp
               '(:in-theory (e/d (rp-gen-tuple)
                                 (rp-range-proof-gen rp-parse-proof rp-proof-to-octets
                                  rp-gen-responses-triples))))))

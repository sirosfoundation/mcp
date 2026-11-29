; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; RP-2: acceptance of range_proof_verify (Annex A clauses A.7.3.4 and
; A.7.3.5; acl2/a7/range/model.lisp); CD-7's analogue.
;
; In words: "range_proof_verify accepts exactly when its parsing and sum checks pass and
; the challenge equals the hash of the encoded statement and of the recomputed first message."
;
; Statement: for every instance, C', n, proof and binding,
; range_proof_verify returns VALID exactly when (1) n is an integer >= 1; (2) the parse of
; A.7.3.4 succeeds with (c, D, z); (3) dot((D_i), (beta_i)) = C'; (4) the generators succeed;
; (5) tr = Tr(DST_CHALLENGE; ...) of A.7.3.5 on binding, the D_i and the recomputed
; A_i = Y0 z_b,i + Y1 z_s,i - D_i c, B_i = D_i (z_b,i - c) + Y1 z_t,i is not ABORT or INVALID
; and c = hash_to_scalar(tr, DST_CHALLENGE_H2S)                         rp-2-accepts
; (rp-verify-conditions, ./model.lisp). When binding meets range_challenge's input conditions
; (rp-binding-ok), tr is an octet string and range_challenge does not abort: it is
; hash_to_scalar(tr, DST_CHALLENGE_H2S), a canonical scalar               rp-2-challenge.
; (2) in detail (the length 36 + 144k, the magic, canonical c and responses, points of G1 that
; decode_G1 accepts with the identity allowed) is RP-6 (b) (./encoding.lisp).
; Hypotheses: none for the equivalence; the input conditions for rp-2-challenge.
; Assumptions: none.

(in-package "ETSI-CD")

(include-book "encoding")
(local (include-book "std/lists/append" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; The parse's challenge is a natural (OS2IP of 32 octets).

(defthm rp-parse-proof-challenge-natp
  (implies (not (equal (rp-parse-proof x k) :invalid))
           (natp (car (rp-parse-proof x k))))
  :rule-classes ((:rewrite)
                 (:type-prescription :corollary
                  (implies (not (equal (rp-parse-proof x k) :invalid))
                           (natp (car (rp-parse-proof x k))))))
  :hints (("Goal" :in-theory (disable (:definition rp-read-digits)))))

;; ---------------------------------------------------------------------------------------------
;; RP-2: the equivalence

(local
 (defthm rp-range-bases-not-abort
   (implies (and (integerp n) (<= 1 n))
            (not (equal (rp-range-bases n) :abort)))
   :hints (("Goal" :use rp-range-bases-shape
            :in-theory (disable rp-range-bases-shape rp-range-bases)))))

(defthm rp-2-accepts
  (iff (equal (rp-range-proof-verify inst c-prime n proof binding) :valid)
       (rp-verify-conditions inst c-prime n proof binding))
  :hints (("Goal" :in-theory (e/d (rp-range-challenge)
                                  (rp-parse-proof rp-challenge-input rp-range-bases rp-recompute-a
                                   rp-recompute-b mm-dot mm-commitment-generators
                                   (:e mm-commitment-generators) (:e mm-create-generators)))
           :cases ((and (integerp n) (<= 1 n))))
          ("Subgoal 2" :in-theory (enable rp-range-bases))))

;; ---------------------------------------------------------------------------------------------
;; RP-2, second sentence: the transcript under the input conditions

(local
 (defthm rp-true-listp-when-octetsp
   (implies (mm-octetsp x) (true-listp x))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local (in-theory (disable mm-octetsp)))

(local
 (defthm rp-octetsp-of-append
   (implies (and (mm-octetsp a) (mm-octetsp b))
            (mm-octetsp (append a b)))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm rp-octetsp-of-true-list-fix
   (implies (mm-octetsp a)
            (mm-octetsp (true-list-fix a)))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm rp-true-listp-of-sha-256-bytes
   (true-listp (sha2::sha-256-bytes x))
   :hints (("Goal" :in-theory (enable sha2::sha-256-bytes sha2::sha-256)))))

(local
 (defthm rp-octetsp-when-all-unsigned-byte-p
   (implies (and (acl2::all-unsigned-byte-p 8 x) (true-listp x))
            (mm-octetsp x))
   :hints (("Goal" :in-theory (enable mm-octetsp acl2::all-unsigned-byte-p
                                      acl2::unsigned-byte-listp)))))

(local
 (defthm rp-octetsp-of-sha256
   (and (mm-octetsp (sha2::sha-256-bytes x))
        (equal (len (sha2::sha-256-bytes x)) 32))))

(local
 (defthm rp-octetsp-of-point-to-octets
   (and (mm-octetsp (mm-point-to-octets-e1 p))
        (equal (len (mm-point-to-octets-e1 p)) 48))
   :hints (("Goal" :in-theory (enable mm-octetsp curve-g1-encode-octets curve-g1-encode-len)))))

(local
 (defthm rp-serialize-g1-fields
   (implies (mm-in-g1 ps)
            (and (mm-octetsp (mm-serialize (mm-g1-fields ps)))
                 (equal (len (mm-serialize (mm-g1-fields ps))) (* 48 (len ps)))))
   :hints (("Goal" :induct (mm-g1-fields ps)
            :in-theory (enable mm-serialize mm-serialize-element mm-g1-fields)))))

(local
 (defthm rp-a7-uint-when-fits
   (implies (and (natp x) (< x (expt 2 (* 8 n))))
            (equal (a7-uint x n) (mm-i2osp x n)))))

;; A list of Tr fields (label value): labels and values octet strings within the limits.
(local
 (defun rp-tr-fields-ok (fields)
   (if (atom fields)
       (null fields)
     (and (mm-octetsp (car (car fields)))
          (<= (len (car (car fields))) 255)
          (mm-octetsp (cadr (car fields)))
          (< (len (cadr (car fields))) (expt 2 32))
          (rp-tr-fields-ok (cdr fields))))))

(local
 (defthm rp-not-keyword-when-octetsp
   (implies (mm-octetsp x)
            (and (not (equal x :abort)) (not (equal x :invalid))))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm rp-tr-loop-octetsp
   (implies (rp-tr-fields-ok fields)
            (mm-octetsp (a7-tr-loop fields)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u32)))))

(local
 (defthm rp-fail-in-of-field-values
   (implies (rp-tr-fields-ok fields)
            (equal (a7-fail-in (a7-field-values fields)) nil))))

(local
 (defthm rp-tr-octetsp
   (implies (and (rp-tr-fields-ok fields)
                 (mm-octetsp dst)
                 (<= 1 (len dst))
                 (<= (len dst) 255))
            (mm-octetsp (a7-tr dst fields)))
   :hints (("Goal" :in-theory (enable a7-u8) :do-not-induct t))))

(local (in-theory (disable a7-tr a7-uint mm-serialize mm-g1-fields)))

(local
 (defthm rp-challenge-input-octetsp
   (implies (rp-binding-ok inst binding ds as bs)
            (mm-octetsp (rp-challenge-input inst binding ds as bs)))
   :hints (("Goal" :in-theory (enable a7-sha256 a7-env-digest)))))

(defthm rp-2-challenge
  (implies (rp-binding-ok inst binding ds as bs)
           (and (mm-octetsp (rp-challenge-input inst binding ds as bs))
                (equal (rp-range-challenge inst binding ds as bs)
                       (mm-hash-to-scalar (rp-challenge-input inst binding ds as bs)
                                          (rp-inst-dst-challenge-h2s inst)))
                (mm-canonical-scalar (rp-range-challenge inst binding ds as bs))))
  :hints (("Goal" :in-theory (disable rp-challenge-input))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; RP-3: completeness of the range proof (Annex A clauses A.7.3.3,
; A.7.3.4) and of the date instance (A.7.3.7.4, A.7.3.7.5).
;
; In words: "Whatever the randomness, a proof from range_proof_gen passes
; range_proof_verify, and a proof from DateRangeProve passes DateRangeVerify; the length of a
; proof depends only on n."
;
; Statement:
;  (a) for every instance, integer n < 2^32, integer v, integer s, binding and randomness
;      (no hypothesis 0 <= v: range_digits rejects v < 0): whenever range_proof_gen(n, v, s,
;      binding) returns a proof (not INVALID or ABORT),
;      range_proof_verify(Y0 v + Y1 s, n, proof, binding) = VALID      rp-3-completeness;
;  (b) if n is an integer with 1 <= n < 2^32, 0 <= v <= n, s is an integer, the generators
;      succeed and binding meets the input conditions of RP-2, range_proof_gen returns an octet
;      string of 36 + 144 k(n) octets (so it never returns INVALID for such inputs)
;                                                                       rp-3-length;
;  (c) date instance: whenever DateRangeProve(env_context, input, params) returns a proof, the
;      single message of input has an integer value m, and its commitment is D = Y0 m + Y1 s
;      with its opening s, DateRangeVerify(env_context, view(input), params, proof) = params
;                                                                       rp-3-date-completeness;
;  (d) refusals: DateRangeProve returns INVALID whenever date_range_setup rejects, or
;      hi - lo + 1 < min_window, or the message is not one, or s is not canonical, or m < lo or
;      m > hi                                                           rp-3-date-refusals.
;  Non-vacuity witness of (c):
;      if date_range_setup accepts, hi - lo + 1 >= min_window, there is exactly one message,
;      s is canonical, m is an integer with lo <= m <= hi, the generators succeed, the fields of
;      env_context (plugin_index < 2^16, nonce, env) and params meet rp-binding-ok's input
;      conditions, the attribute name is an octet string of fewer than 2^32 octets and
;      D = Y0 m + Y1 s, then DateRangeProve returns an octet string of 36 + 144 k(hi - lo)
;      octets                                                           rp-3-date-proves.
; Hypotheses: 0 <= v <= n in (b) (the condition under which range_proof_gen succeeds; for v < 0
; it returns INVALID); n < 2^32 (A.7.3.1: the last base is invertible mod
; r); in (c) D = Y0 m + Y1 s. In (b), "binding meets the input conditions" is
; (rp-binding-ok inst binding nil nil nil): rp-binding-ok's conditions on the instance and the
; binding; its conditions on the digit commitments and first messages hold for range_proof_gen's
; own (k(n) <= 32 points of G1). Assumptions: none; no property of the hash is used.
; Proof outline: range_proof_gen's proof is the encoding of its tuple (c, D, z) (RP-6); for
; canonical c that tuple is one of RP-6 (a), so range_proof_verify parses it back; the digit
; commitments sum to Y0 v + Y1 s (rp-honest-sum-check, RP-4's book); the recomputed A_i, B_i are
; range_proof_gen's (rp-honest-recompute-a/-b), so the verifier's transcript is the prover's and c
; is its hash; RP-2 then gives VALID. The steps are lemmas over variables (rp-3-honest-abstract,
; rp-3-verify-abstract, rp-3-length-abstract, rp-3-verify-abstract-date) instantiated in the
; minimal theory.

(in-package "ETSI-CD")

(include-book "honest")
(include-book "../date/plugin")

(local (in-theory (disable mm-core-sign-a)))
(local (in-theory (disable mm-commitment-generators (:e mm-commitment-generators)
                           (:e mm-create-generators))))

;; ---------------------------------------------------------------------------------------------
;; (a)

;; range_challenge returned a challenge: its transcript is not a failure and c is its hash.
(local
 (defthm rp-range-challenge-ok
   (implies (not (mm-failp (rp-range-challenge inst binding ds as bs)))
            (and (not (mm-failp (rp-challenge-input inst binding ds as bs)))
                 (equal (rp-range-challenge inst binding ds as bs)
                        (mm-hash-to-scalar (rp-challenge-input inst binding ds as bs)
                                           (rp-inst-dst-challenge-h2s inst)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (rp-range-challenge) (rp-challenge-input))))))

(local
 (defthm rp-true-listp-when-bits
   (implies (rp-bit-vector-p b) (true-listp b))
   :rule-classes :forward-chaining))

;; RP-6 (a) as a rewrite rule.
(local
 (defthm rp-parse-encode-rule
   (implies (and (posp k) (rp-tuple-p k c ds zs))
            (equal (rp-parse-proof (rp-proof-to-octets c ds zs) k)
                   (list c ds zs)))
   :hints (("Goal" :use rp-6-parse-encode
            :in-theory (disable rp-tuple-p rp-parse-proof rp-proof-to-octets)))))

(local
 (defthm rp-len-of-proof-to-octets-rule
   (implies (and (posp k) (rp-tuple-p k c ds zs))
            (equal (len (rp-proof-to-octets c ds zs)) (+ 36 (* 144 k))))
   :hints (("Goal" :use rp-6-parse-encode
            :in-theory (disable rp-tuple-p rp-parse-proof rp-proof-to-octets)))))

;; range_proof_gen, when its subroutines succeed, is the encoding of its tuple.
(local
 (defthm rp-gen-is-encoding
   (let* ((bs (rp-range-bases n))
          (k (len bs))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (digits (rp-range-digits v n))
          (rands (rp-digit-rands bs s rng))
          (ds (rp-digit-commitments digits rands y0 y1))
          (masks (rp-masks k (nthcdr (- k 1) rng)))
          (c (rp-range-challenge inst binding ds (rp-a-points masks y0 y1)
                                 (rp-b-points ds masks y1))))
     (implies (and (not (mm-failp digits))
                   (not (mm-failp gens))
                   (not (mm-failp c)))
              (equal (rp-range-proof-gen inst n v s binding rng)
                     (rp-proof-to-octets c ds (rp-responses c digits rands masks)))))
   :hints (("Goal" :in-theory (disable rp-range-digits rp-range-bases rp-digit-rands rp-masks
                                       rp-digit-commitments rp-a-points rp-b-points
                                       rp-range-challenge rp-challenge-input rp-responses
                                       rp-proof-to-octets)))))

(local
 (defthm rp-range-digits-ok-n-2
   (implies (not (mm-failp (rp-range-digits v n)))
            (and (integerp n) (<= 1 n)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (rp-range-digits rp-range-bases)
                                   ((:definition rp-pow2-bases)
                                    (:definition rp-binary-digits)))))))

(local
 (defthm rp-gen-ok-parts
   (let* ((bs (rp-range-bases n))
          (k (len bs))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (digits (rp-range-digits v n))
          (rands (rp-digit-rands bs s rng))
          (ds (rp-digit-commitments digits rands y0 y1))
          (masks (rp-masks k (nthcdr (- k 1) rng)))
          (c (rp-range-challenge inst binding ds (rp-a-points masks y0 y1)
                                 (rp-b-points ds masks y1))))
     (implies (not (mm-failp (rp-range-proof-gen inst n v s binding rng)))
              (and (not (mm-failp digits))
                   (not (mm-failp gens))
                   (not (mm-failp c)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable rp-range-digits rp-range-bases rp-digit-rands rp-masks
                                       rp-digit-commitments rp-a-points rp-b-points
                                       rp-range-challenge rp-challenge-input rp-responses
                                       rp-proof-to-octets)))))

(local
 (defthm rp-integer-listp-when-valid
   (implies (and (mm-valid-scalars x) (true-listp x))
            (integer-listp x))
   :hints (("Goal" :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm rp-integer-listp-when-bits
   (implies (rp-bit-vector-p b) (integer-listp b))))

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/integer-length" :dir :system))
   (defthm rp-posp-of-integer-length
     (implies (and (integerp n) (<= 1 n))
              (posp (integer-length n))))
   (defthm rp-integer-length-positive
     (implies (and (integerp n) (<= 1 n))
              (< 0 (integer-length n)))
     :rule-classes (:rewrite :linear))))

(local
 (defthm rp-consp-when-len-positive
   (implies (< 0 (len x)) (consp x))))

;; The terms of range_proof_gen (A.7.3.3), as abbreviations for the hints below.
(local (defmacro rp3-k () '(len (rp-range-bases n))))
(local (defmacro rp3-y0 () '(nth 0 (mm-commitment-generators *mm-api-id*))))
(local (defmacro rp3-y1 () '(nth 1 (mm-commitment-generators *mm-api-id*))))
(local (defmacro rp3-digits () '(rp-range-digits v n)))
(local (defmacro rp3-rands () '(rp-digit-rands (rp-range-bases n) s rng)))
(local (defmacro rp3-ds () '(rp-digit-commitments (rp3-digits) (rp3-rands) (rp3-y0) (rp3-y1))))
(local (defmacro rp3-masks () '(rp-masks (rp3-k) (nthcdr (- (rp3-k) 1) rng))))
(local (defmacro rp3-as () '(rp-a-points (rp3-masks) (rp3-y0) (rp3-y1))))
(local (defmacro rp3-bps () '(rp-b-points (rp3-ds) (rp3-masks) (rp3-y1))))
(local (defmacro rp3-c () '(rp-range-challenge inst binding (rp3-ds) (rp3-as) (rp3-bps))))
(local (defmacro rp3-zs () '(rp-responses (rp3-c) (rp3-digits) (rp3-rands) (rp3-masks))))
(local (defmacro rp3-gen () '(rp-range-proof-gen inst n v s binding rng)))
(local (defmacro rp3-cp () '(mm-g1-add (mm-g1-mul (rp3-y0) v) (mm-g1-mul (rp3-y1) s))))

;; The shapes of range_proof_gen's values for 1 <= n < 2^32, 0 <= v <= n, an integer s and
;; generators that succeed.
(local
 (defthm rp-3-shape
   (let* ((bs (rp-range-bases n))
          (k (len bs))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (digits (rp-range-digits v n))
          (rands (rp-digit-rands bs s rng))
          (masks (rp-masks k (nthcdr (- k 1) rng))))
     (implies (and (integerp n) (<= 1 n) (< n (expt 2 32))
                   (integerp v) (<= 0 v) (<= v n)
                   (integerp s)
                   (not (mm-failp gens)))
              (and (posp k)
                   (mm-g1p y0) (mm-g1p y1)
                   (not (mm-failp digits))
                   (rp-bit-vector-p digits) (equal (len digits) k)
                   (integer-listp rands) (true-listp rands) (mm-valid-scalars rands)
                   (equal (len rands) k)
                   (rp-triples-p masks) (equal (len masks) k))))
   :rule-classes nil
   :hints (("Goal"
            :use (rp-1-digits
                  (:instance cd3-commitment-generators-facts (api-id *mm-api-id*))
                  (:instance rp-digit-rands-shape (bases (rp-range-bases n)))
                  (:instance rp-digit-rands-valid (bases (rp-range-bases n)))
                  (:instance rp-masks-shape (k (rp3-k)) (rng (nthcdr (- (rp3-k) 1) rng))))
            :in-theory (disable rp-range-bases rp-range-digits rp-digit-rands rp-masks
                                integer-length rp-digit-rands-shape rp-digit-rands-valid
                                rp-masks-shape)))))

;; If range_proof_gen's digits are not INVALID, 1 <= n and 0 <= v <= n (RP-1 (c), (d)).
(local
 (defthm rp-3-n-facts
   (implies (and (integerp n) (integerp v) (not (mm-failp (rp-range-digits v n))))
            (and (<= 1 n) (<= 0 v) (<= v n)))
   :rule-classes nil
   :hints (("Goal" :use (rp-range-digits-ok-n-2 rp-1-digits-above rp-1-digits-negative)
            :in-theory (disable rp-range-digits)))))

;; Honest values, for arbitrary points and lists: the encoded tuple is one of RP-6 (a), and the
;; recomputed first messages are range_proof_gen's, so the transcript is the same.
(local
 (defthm rp-3-honest-abstract
   (let* ((ds (rp-digit-commitments digits rands y0 y1))
          (zs (rp-responses c digits rands masks))
          (tr (rp-challenge-input inst binding ds (rp-a-points masks y0 y1)
                                  (rp-b-points ds masks y1)))
          (tr2 (rp-challenge-input inst binding ds (rp-recompute-a ds zs c y0 y1)
                                   (rp-recompute-b ds zs c y1))))
     (implies (and (posp k)
                   (mm-g1p y0) (mm-g1p y1)
                   (rp-bit-vector-p digits) (equal (len digits) k)
                   (integer-listp rands) (true-listp rands) (mm-valid-scalars rands)
                   (equal (len rands) k)
                   (rp-triples-p masks) (equal (len masks) k)
                   (mm-canonical-scalar c)
                   (not (mm-failp tr))
                   (equal c (mm-hash-to-scalar tr dst)))
              (and (rp-tuple-p k c ds zs)
                   (not (mm-failp tr2))
                   (equal c (mm-hash-to-scalar tr2 dst)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-canonical-scalar)
                                   (rp-digit-commitments rp-responses rp-challenge-input
                                    rp-a-points rp-b-points rp-recompute-a rp-recompute-b
                                    rp-digit-commitments-are-open-points mm-hash-to-scalar
                                    rp-triple-p))))))

;; range_proof_verify accepts the encoding of a tuple of RP-6 (a) whose digit commitments sum to
;; C' and whose challenge is the hash of its recomputed transcript.
(local
 (defthm rp-3-verify-abstract
   (let* ((gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (tr (rp-challenge-input inst binding ds (rp-recompute-a ds zs c y0 y1)
                                  (rp-recompute-b ds zs c y1))))
     (implies (and (integerp n) (<= 1 n)
                   (posp (len (rp-range-bases n)))
                   (rp-tuple-p (len (rp-range-bases n)) c ds zs)
                   (equal (mm-dot ds (rp-range-bases n)) cp)
                   (not (mm-failp gens))
                   (not (mm-failp tr))
                   (equal c (mm-hash-to-scalar tr (rp-inst-dst-challenge-h2s inst)))
                   (equal proof (rp-proof-to-octets c ds zs)))
              (equal (rp-range-proof-verify inst cp n proof binding) :valid)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (rp-2-accepts rp-verify-conditions rp-checks-but-challenge)
                                   (rp-range-proof-verify rp-parse-proof rp-proof-to-octets
                                    rp-tuple-p rp-challenge-input rp-recompute-a
                                    rp-recompute-b mm-dot rp-range-bases mm-hash-to-scalar
                                    rp-range-bases-shape))))))

(defthm rp-3-completeness
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (proof (rp-range-proof-gen inst n v s binding rng)))
    (implies (and (integerp n) (< n (expt 2 32))
                  (integerp v)
                  (integerp s)
                  (not (mm-failp proof)))
             (equal (rp-range-proof-verify inst
                                           (mm-g1-add (mm-g1-mul (nth 0 gens) v)
                                                      (mm-g1-mul (nth 1 gens) s))
                                           n proof binding)
                    :valid)))
  :hints (("Goal"
           :use (rp-gen-ok-parts
                 rp-3-n-facts
                 rp-gen-is-encoding
                 rp-3-shape
                 (:instance rp-range-challenge-canonical
                            (ds (rp3-ds)) (as (rp3-as)) (bs (rp3-bps)))
                 (:instance rp-range-challenge-ok (ds (rp3-ds)) (as (rp3-as)) (bs (rp3-bps)))
                 (:instance rp-3-honest-abstract
                            (k (rp3-k)) (y0 (rp3-y0)) (y1 (rp3-y1)) (digits (rp3-digits))
                            (rands (rp3-rands)) (masks (rp3-masks)) (c (rp3-c))
                            (dst (rp-inst-dst-challenge-h2s inst)))
                 (:instance rp-honest-sum-check (y0 (rp3-y0)) (y1 (rp3-y1)))
                 (:instance rp-3-verify-abstract
                            (c (rp3-c)) (ds (rp3-ds)) (zs (rp3-zs)) (cp (rp3-cp))
                            (proof (rp3-gen))))
           :in-theory (union-theories (theory 'minimal-theory) '(natp)))))

;; ---------------------------------------------------------------------------------------------
;; (b) the length of a proof

(local
 (defthm rp-octetsp-of-append
   (implies (and (mm-octetsp a) (mm-octetsp b))
            (mm-octetsp (append a b)))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local (in-theory (disable mm-octetsp)))

(local
 (defthm rp-octetsp-of-point
   (mm-octetsp (mm-point-to-octets-e1 p))
   :hints (("Goal" :in-theory (enable mm-octetsp curve-g1-encode-octets)))))

(local
 (defthm rp-octetsp-of-digits-to-octets
   (mm-octetsp (rp-digits-to-octets ds zs))))

(local
 (defthm rp-octetsp-of-proof-to-octets
   (mm-octetsp (rp-proof-to-octets c ds zs))))

(local
 (defthm rp-binding-ok-split
   (equal (rp-binding-ok inst binding ds as bs)
          (and (rp-binding-ok inst binding nil nil nil)
               (rp-points-field-p ds)
               (rp-points-field-p as)
               (rp-points-field-p bs)))
   :rule-classes nil))

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/integer-length" :dir :system))
   (defthm rp-integer-length-at-most-32
     (implies (and (integerp n) (<= 1 n) (< n (expt 2 32)))
              (<= (integer-length n) 32))
     :rule-classes (:rewrite :linear))))

(local
 (defthm rp-points-field-p-of-points
   (implies (and (true-listp ps) (mm-in-g1 ps) (<= (len ps) 32))
            (rp-points-field-p ps))))

(local
 (defthm rp-a-points-shape
   (and (true-listp (rp-a-points masks y0 y1))
        (mm-in-g1 (rp-a-points masks y0 y1))
        (equal (len (rp-a-points masks y0 y1)) (len masks)))
   :hints (("Goal" :in-theory (enable rp-a-points curve-g1p-of-add)))))

(local
 (defthm rp-b-points-shape
   (and (true-listp (rp-b-points ds masks y1))
        (mm-in-g1 (rp-b-points ds masks y1))
        (equal (len (rp-b-points ds masks y1)) (len ds)))
   :hints (("Goal" :in-theory (enable rp-b-points curve-g1p-of-add)))))

;; range_proof_gen's challenge is range_challenge's hash, a canonical scalar, when binding meets
;; the input conditions.
(local
 (defthm rp-gen-challenge-canonical
   (let* ((bs (rp-range-bases n))
          (k (len bs))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (digits (rp-range-digits v n))
          (rands (rp-digit-rands bs s rng))
          (ds (rp-digit-commitments digits rands y0 y1))
          (masks (rp-masks k (nthcdr (- k 1) rng))))
     (implies (and (integerp n) (<= 1 n) (< n (expt 2 32))
                   (integerp v) (<= 0 v) (<= v n)
                   (rp-binding-ok inst binding nil nil nil))
              (mm-canonical-scalar
               (rp-range-challenge inst binding ds (rp-a-points masks y0 y1)
                                   (rp-b-points ds masks y1)))))
   :hints (("Goal"
            :use (rp-1-digits rp-range-bases-shape
                  (:instance rp-binding-ok-split
                             (ds (rp-digit-commitments (rp-range-digits v n)
                                                       (rp-digit-rands (rp-range-bases n) s rng)
                                                       (nth 0 (mm-commitment-generators
                                                               *mm-api-id*))
                                                       (nth 1 (mm-commitment-generators
                                                               *mm-api-id*))))
                             (as (rp-a-points (rp-masks (integer-length n)
                                                        (nthcdr (+ -1 (integer-length n)) rng))
                                              (nth 0 (mm-commitment-generators *mm-api-id*))
                                              (nth 1 (mm-commitment-generators *mm-api-id*))))
                             (bs (rp-b-points (rp-digit-commitments
                                               (rp-range-digits v n)
                                               (rp-digit-rands (rp-range-bases n) s rng)
                                               (nth 0 (mm-commitment-generators *mm-api-id*))
                                               (nth 1 (mm-commitment-generators *mm-api-id*)))
                                              (rp-masks (integer-length n)
                                                        (nthcdr (+ -1 (integer-length n)) rng))
                                              (nth 1 (mm-commitment-generators *mm-api-id*)))))
                  (:instance rp-2-challenge
                             (ds (rp-digit-commitments (rp-range-digits v n)
                                                       (rp-digit-rands (rp-range-bases n) s rng)
                                                       (nth 0 (mm-commitment-generators
                                                               *mm-api-id*))
                                                       (nth 1 (mm-commitment-generators
                                                               *mm-api-id*))))
                             (as (rp-a-points (rp-masks (integer-length n)
                                                        (nthcdr (+ -1 (integer-length n)) rng))
                                              (nth 0 (mm-commitment-generators *mm-api-id*))
                                              (nth 1 (mm-commitment-generators *mm-api-id*))))
                             (bs (rp-b-points (rp-digit-commitments
                                               (rp-range-digits v n)
                                               (rp-digit-rands (rp-range-bases n) s rng)
                                               (nth 0 (mm-commitment-generators *mm-api-id*))
                                               (nth 1 (mm-commitment-generators *mm-api-id*)))
                                              (rp-masks (integer-length n)
                                                        (nthcdr (+ -1 (integer-length n)) rng))
                                              (nth 1 (mm-commitment-generators *mm-api-id*))))))
            :in-theory (disable rp-binding-ok rp-2-challenge rp-range-challenge
                                rp-challenge-input rp-range-digits rp-range-bases rp-digit-rands
                                rp-masks rp-digit-commitments rp-a-points rp-b-points
                                rp-points-field-p integer-length)))))

(local
 (defthm rp-consp-of-proof-to-octets
   (consp (rp-proof-to-octets c ds zs))
   :rule-classes :type-prescription))

(local
 (defthm rp-not-fail-when-canonical
   (implies (mm-canonical-scalar x) (not (mm-failp x)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable mm-canonical-scalar)))))

;; The encoding of a tuple of RP-6 (a) is an octet string of 36 + 144 k(n) octets.
(local
 (defthm rp-3-length-abstract
   (implies (and (integerp n) (<= 1 n)
                 (posp (len (rp-range-bases n)))
                 (rp-tuple-p (len (rp-range-bases n)) c ds zs)
                 (equal proof (rp-proof-to-octets c ds zs)))
            (and (not (mm-failp proof))
                 (mm-octetsp proof)
                 (equal (len proof) (+ 36 (* 144 (integer-length n))))))
   :rule-classes nil
   :hints (("Goal" :use (rp-range-bases-shape
                         (:instance rp-len-of-proof-to-octets-rule (k (len (rp-range-bases n)))))
            :in-theory (disable rp-range-bases-shape rp-len-of-proof-to-octets-rule rp-tuple-p
                                rp-proof-to-octets rp-range-bases integer-length)))))

(defthm rp-3-length
  (let ((proof (rp-range-proof-gen inst n v s binding rng)))
    (implies (and (integerp n) (<= 1 n) (< n (expt 2 32))
                  (integerp v) (<= 0 v) (<= v n)
                  (integerp s)
                  (not (mm-failp (mm-commitment-generators *mm-api-id*)))
                  (rp-binding-ok inst binding nil nil nil))
             (and (not (mm-failp proof))
                  (mm-octetsp proof)
                  (equal (len proof) (+ 36 (* 144 (integer-length n)))))))
  :rule-classes nil
  :hints (("Goal"
           :use (rp-3-shape
                 rp-gen-challenge-canonical
                 (:instance rp-not-fail-when-canonical (x (rp3-c)))
                 rp-gen-is-encoding
                 (:instance rp-range-challenge-ok (ds (rp3-ds)) (as (rp3-as)) (bs (rp3-bps)))
                 (:instance rp-3-honest-abstract
                            (k (rp3-k)) (y0 (rp3-y0)) (y1 (rp3-y1)) (digits (rp3-digits))
                            (rands (rp3-rands)) (masks (rp3-masks)) (c (rp3-c))
                            (dst (rp-inst-dst-challenge-h2s inst)))
                 (:instance rp-3-length-abstract
                            (c (rp3-c)) (ds (rp3-ds)) (zs (rp3-zs)) (proof (rp3-gen))))
           :in-theory (theory 'minimal-theory))))

;; ---------------------------------------------------------------------------------------------
;; (c), (d) the date instance

;; What date_range_setup accepts: naturals lo < hi < 2^32.
(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
(defthm dr-expt-2-non-integer
   (implies (not (integerp b))
            (equal (expt 2 b) 1)))

(defthm dr-from-yyyymmdd-shape
   (implies (and (natp n) (not (equal (dr-date-from-yyyymmdd n) :invalid)))
            (let ((x (dr-date-from-yyyymmdd n)))
              (and (integerp (car x)) (<= 1900 (car x))
                   (integerp (nth 1 x)) (<= 1 (nth 1 x))
                   (integerp (nth 2 x)) (<= 1 (nth 2 x)))))
   :hints (("Goal" :in-theory (enable dr-date-from-yyyymmdd))))

(defthm dr-decode-bound-shape
   (implies (and (not (equal (mv-nth 0 (dr-decode-bound present rest)) :invalid))
                 (not (equal (mv-nth 0 (dr-decode-bound present rest)) :none)))
            (let ((x (mv-nth 0 (dr-decode-bound present rest))))
              (and (integerp (car x)) (<= 1900 (car x))
                   (integerp (nth 1 x)) (<= 1 (nth 1 x))
                   (integerp (nth 2 x)) (<= 1 (nth 2 x)))))
   :rule-classes (:rewrite
                  (:forward-chaining :trigger-terms ((mv-nth 0 (dr-decode-bound present rest)))))
   :hints (("Goal" :in-theory (enable dr-decode-bound dr-date-from-yyyymmdd))))

(defthm dr-setup-range
   (implies (not (equal (dr-date-range-setup attr params) :invalid))
            (let ((lo (nth 0 (dr-date-range-setup attr params)))
                  (hi (nth 1 (dr-date-range-setup attr params))))
              (and (natp lo) (natp hi) (< lo hi) (< hi (expt 2 32)))))
   :hints (("Goal" :in-theory (e/d (dr-date-range-setup dr-decode-date-params
                                    dr-date-attribute-bits)
                                   (dr-decode-bound dr-encode-date-params)))))))

;; The terms of DateRangeProve (A.7.3.7.4), as abbreviations for the hints below.
(local (defmacro dr3-lo () '(nth 0 (dr-date-range-setup (a7-ci-attribute input) params))))
(local (defmacro dr3-hi () '(nth 1 (dr-date-range-setup (a7-ci-attribute input) params))))
(local (defmacro dr3-m () '(a7-cm-value (nth 0 (a7-ci-messages input)))))
(local (defmacro dr3-s () '(a7-cm-opening (nth 0 (a7-ci-messages input)))))
(local (defmacro dr3-d () '(a7-cm-commitment (nth 0 (a7-ci-messages input)))))
(local (defmacro dr3-binding ()
         '(list ec (a7-attr-name (a7-ci-attribute input)) params (dr3-lo) (dr3-hi) (dr3-d))))

;; (a) with C' and the proof as variables.
(local
 (defthm rp-3-completeness-cp
   (implies (and (integerp n) (< n (expt 2 32))
                 (integerp v)
                 (integerp s)
                 (equal proof (rp-range-proof-gen inst n v s binding rng))
                 (not (mm-failp proof))
                 (equal cp (mm-g1-add (mm-g1-mul (nth 0 (mm-commitment-generators *mm-api-id*))
                                                 v)
                                      (mm-g1-mul (nth 1 (mm-commitment-generators *mm-api-id*))
                                                 s))))
            (equal (rp-range-proof-verify inst cp n proof binding) :valid))
   :rule-classes nil
   :hints (("Goal" :use rp-3-completeness
            :in-theory (theory 'minimal-theory)))))

;; range_proof_gen returned a proof, so the generators succeeded.
(local
 (defthm rp-3-gens-ok
   (implies (and (equal proof (rp-range-proof-gen inst n v s binding rng))
                 (not (mm-failp proof)))
            (not (mm-failp (mm-commitment-generators *mm-api-id*))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable rp-range-digits rp-range-bases rp-digit-rands rp-masks
                                       rp-digit-commitments rp-a-points rp-b-points
                                       rp-range-challenge rp-responses rp-proof-to-octets)))))

;; C' = D - Y0 lo = Y0 (m - lo) + Y1 s for D = Y0 m + Y1 s.
(local
 (defthm rp-3-c-prime
   (implies (and (mm-g1p y0) (mm-g1p y1) (integerp m) (integerp s) (integerp lo)
                 (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s))))
            (equal (mm-g1-sub d (mm-g1-mul y0 lo))
                   (mm-g1-add (mm-g1-mul y0 (- m lo)) (mm-g1-mul y1 s))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable g1-algebra-rules)))))

;; DateRangeProve returned a proof: what it checked, and the proof is range_proof_gen's.
(local
 (defthm rp-3-prove-facts
   (let* ((setup (dr-date-range-setup (a7-ci-attribute input) params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (msg (nth 0 (a7-ci-messages input)))
          (m (a7-cm-value msg))
          (s (a7-cm-opening msg))
          (d (a7-cm-commitment msg))
          (proof (dr-date-range-prove mw ec input params rng)))
     (implies (not (mm-failp proof))
              (and (not (equal setup :invalid))
                   (equal (len (a7-ci-messages input)) 1)
                   (mm-canonical-scalar s)
                   (<= lo m)
                   (equal proof
                          (rp-range-proof-gen *dr-instance* (- hi lo) (- m lo) s
                                              (list ec (a7-attr-name (a7-ci-attribute input))
                                                    params lo hi d)
                                              rng)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable dr-date-range-setup rp-range-proof-gen)))))

(local
 (defthm rp-3-date-arith
   (implies (and (natp lo) (natp hi) (< lo hi) (< hi (expt 2 32))
                 (integerp m) (<= lo m))
            (and (integerp (- hi lo))
                 (< (- hi lo) (expt 2 32))
                 (natp (- m lo))
                 (integerp lo)))
   :rule-classes nil))

(local
 (defthm rp-3-integerp-when-canonical
   (implies (mm-canonical-scalar x) (integerp x))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm rp-3-view-commitments
   (implies (equal (len cms) 1)
            (and (equal (len (a7-cm-commitments cms)) 1)
                 (equal (nth 0 (a7-cm-commitments cms)) (a7-cm-commitment (nth 0 cms)))))
   :hints (("Goal" :expand ((a7-cm-commitments cms) (a7-cm-commitments (cdr cms)))))))

;; DateRangeVerify on view(input) returns params when range_proof_verify accepts.
(local
 (defthm rp-3-verify-abstract-date
   (let* ((setup (dr-date-range-setup (a7-ci-attribute input) params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (gens (mm-commitment-generators *mm-api-id*))
          (d (a7-cm-commitment (nth 0 (a7-ci-messages input)))))
     (implies (and (not (equal setup :invalid))
                   (equal (len (a7-ci-messages input)) 1)
                   (not (mm-failp gens))
                   (equal (rp-range-proof-verify *dr-instance* (mm-g1-sub d (mm-g1-mul (nth 0 gens) lo))
                                                 (- hi lo) proof
                                                 (list ec (a7-attr-name (a7-ci-attribute input))
                                                       params lo hi d))
                          :valid))
              (equal (dr-date-range-verify ec (a7-view input) params proof) params)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (a7-view)
                                   (dr-date-range-setup rp-range-proof-verify rp-2-accepts
                                    rp-verify-conditions rp-checks-but-challenge rp-parse-proof
                                    a7-cm-commitments mm-commitment-generators
                                    g1-algebra-rules))))))

(defthm rp-3-date-completeness
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (msg (nth 0 (a7-ci-messages input)))
         (proof (dr-date-range-prove mw ec input params rng)))
    (implies (and (not (mm-failp proof))
                  (integerp (a7-cm-value msg))
                  (equal (a7-cm-commitment msg)
                         (mm-g1-add (mm-g1-mul (nth 0 gens) (a7-cm-value msg))
                                    (mm-g1-mul (nth 1 gens) (a7-cm-opening msg)))))
             (equal (dr-date-range-verify ec (a7-view input) params proof) params)))
  :rule-classes nil
  :hints (("Goal"
           :use (rp-3-prove-facts
                 (:instance dr-setup-range (attr (a7-ci-attribute input)))
                 (:instance rp-3-date-arith
                            (lo (dr3-lo)) (hi (dr3-hi)) (m (dr3-m)))
                 (:instance rp-3-integerp-when-canonical (x (dr3-s)))
                 (:instance rp-3-gens-ok
                            (inst *dr-instance*) (n (- (dr3-hi) (dr3-lo)))
                            (v (- (dr3-m) (dr3-lo))) (s (dr3-s)) (binding (dr3-binding))
                            (proof (dr-date-range-prove mw ec input params rng)))
                 (:instance cd3-commitment-generators-facts (api-id *mm-api-id*))
                 (:instance rp-3-c-prime
                            (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                            (y1 (nth 1 (mm-commitment-generators *mm-api-id*)))
                            (d (dr3-d)) (m (dr3-m)) (s (dr3-s)) (lo (dr3-lo)))
                 (:instance rp-3-completeness-cp
                            (inst *dr-instance*)
                            (cp (mm-g1-sub (dr3-d) (mm-g1-mul (nth 0 (mm-commitment-generators
                                                                      *mm-api-id*))
                                                              (dr3-lo))))
                            (n (- (dr3-hi) (dr3-lo)))
                            (v (- (dr3-m) (dr3-lo)))
                            (s (dr3-s))
                            (binding (dr3-binding))
                            (proof (dr-date-range-prove mw ec input params rng)))
                 (:instance rp-3-verify-abstract-date
                            (proof (dr-date-range-prove mw ec input params rng))))
           :in-theory (union-theories (theory 'minimal-theory) '(natp)))))

;; (d) the refusals of DateRangeProve.
(defthm rp-3-date-refusals
  (let* ((setup (dr-date-range-setup (a7-ci-attribute input) params))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (msg (nth 0 (a7-ci-messages input)))
         (m (a7-cm-value msg))
         (s (a7-cm-opening msg)))
    (implies (or (equal setup :invalid)
                 (< (+ (- hi lo) 1) mw)
                 (not (equal (len (a7-ci-messages input)) 1))
                 (not (mm-canonical-scalar s))
                 (< m lo)
                 (> m hi))
             (equal (dr-date-range-prove mw ec input params rng) :invalid)))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable dr-date-range-setup rp-range-proof-gen))))

;; ---------------------------------------------------------------------------------------------
;; Non-vacuity of (c): DateRangeProve returns a proof on every admissible input

;; (b) with the proof as a variable.
(local
 (defthm rp-3-length-proof
   (implies (and (equal proof (rp-range-proof-gen inst n v s binding rng))
                 (integerp n) (<= 1 n) (< n (expt 2 32))
                 (integerp v) (<= 0 v) (<= v n)
                 (integerp s)
                 (not (mm-failp (mm-commitment-generators *mm-api-id*)))
                 (rp-binding-ok inst binding nil nil nil))
            (and (not (mm-failp proof))
                 (mm-octetsp proof)
                 (equal (len proof) (+ 36 (* 144 (integer-length n))))))
   :rule-classes nil
   :hints (("Goal" :use rp-3-length :in-theory (theory 'minimal-theory)))))

(local
 (defthm rp-3-date-arith-2
   (implies (and (natp lo) (natp hi) (< lo hi) (< hi (expt 2 32))
                 (integerp m) (<= lo m) (<= m hi))
            (and (< lo (expt 2 32))
                 (integerp (- hi lo)) (<= 1 (- hi lo)) (< (- hi lo) (expt 2 32))
                 (integerp (- m lo)) (<= 0 (- m lo)) (<= (- m lo) (- hi lo))))
   :rule-classes nil))

;; The binding of DateRangeProve meets the input conditions of RP-2.
(local
 (defthm rp-3-date-binding-ok
   (implies (and (natp lo) (< lo (expt 2 32)) (natp hi) (< hi (expt 2 32))
                 (natp (a7-ec-plugin-index ec)) (< (a7-ec-plugin-index ec) (expt 2 16))
                 (rp-field-octets-p (a7-ec-nonce ec))
                 (rp-field-octets-p (a7-ec-env ec))
                 (rp-field-octets-p params)
                 (rp-field-octets-p name)
                 (mm-g1p d))
            (rp-binding-ok *dr-instance* (list ec name params lo hi d) nil nil nil))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (rp-binding-ok) (rp-field-octets-p))))))

(local
 (defthm rp-3-g1p-of-commitment
   (implies (and (mm-g1p y0) (mm-g1p y1) (integerp m) (integerp s)
                 (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s))))
            (mm-g1p d))
   :rule-classes nil))

;; DateRangeProve's checks pass, so it returns range_proof_gen's value.
(local
 (defthm rp-3-prove-is-gen
   (let* ((setup (dr-date-range-setup (a7-ci-attribute input) params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (msg (nth 0 (a7-ci-messages input)))
          (m (a7-cm-value msg))
          (s (a7-cm-opening msg))
          (d (a7-cm-commitment msg)))
     (implies (and (not (equal setup :invalid))
                   (<= mw (+ (- hi lo) 1))
                   (equal (len (a7-ci-messages input)) 1)
                   (mm-canonical-scalar s)
                   (integerp m) (<= lo m) (<= m hi))
              (equal (dr-date-range-prove mw ec input params rng)
                     (rp-range-proof-gen *dr-instance* (- hi lo) (- m lo) s
                                         (list ec (a7-attr-name (a7-ci-attribute input))
                                               params lo hi d)
                                         rng))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable dr-date-range-setup rp-range-proof-gen)))))

;; The hypotheses of the witness give range_proof_gen's input conditions (those of (b)).
(local
 (defthm rp-3-date-args
   (let* ((gens (mm-commitment-generators *mm-api-id*))
          (setup (dr-date-range-setup (a7-ci-attribute input) params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (msg (nth 0 (a7-ci-messages input)))
          (m (a7-cm-value msg))
          (s (a7-cm-opening msg)))
     (implies (and (not (equal setup :invalid))
                   (mm-canonical-scalar s)
                   (integerp m) (<= lo m) (<= m hi)
                   (not (mm-failp gens))
                   (natp (a7-ec-plugin-index ec)) (< (a7-ec-plugin-index ec) (expt 2 16))
                   (rp-field-octets-p (a7-ec-nonce ec))
                   (rp-field-octets-p (a7-ec-env ec))
                   (rp-field-octets-p params)
                   (rp-field-octets-p (a7-attr-name (a7-ci-attribute input)))
                   (equal (a7-cm-commitment msg)
                          (mm-g1-add (mm-g1-mul (nth 0 gens) m) (mm-g1-mul (nth 1 gens) s))))
              (and (integerp (- hi lo)) (<= 1 (- hi lo)) (< (- hi lo) (expt 2 32))
                   (integerp (- m lo)) (<= 0 (- m lo)) (<= (- m lo) (- hi lo))
                   (integerp s)
                   (rp-binding-ok *dr-instance*
                                  (list ec (a7-attr-name (a7-ci-attribute input)) params lo hi
                                        (a7-cm-commitment msg))
                                  nil nil nil))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance dr-setup-range (attr (a7-ci-attribute input)))
                  (:instance rp-3-date-arith-2 (lo (dr3-lo)) (hi (dr3-hi)) (m (dr3-m)))
                  (:instance rp-3-integerp-when-canonical (x (dr3-s)))
                  (:instance cd3-commitment-generators-facts (api-id *mm-api-id*))
                  (:instance rp-3-g1p-of-commitment
                             (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                             (y1 (nth 1 (mm-commitment-generators *mm-api-id*)))
                             (m (dr3-m)) (s (dr3-s)) (d (dr3-d)))
                  (:instance rp-3-date-binding-ok
                             (lo (dr3-lo)) (hi (dr3-hi))
                             (name (a7-attr-name (a7-ci-attribute input))) (d (dr3-d))))
            :in-theory (union-theories (theory 'minimal-theory) '(natp))))))

;; The non-vacuity witness of (c): on every input that meets the hypotheses of (c) and the input
;; conditions, DateRangeProve returns an octet string of 36 + 144 k(hi - lo) octets.
(defthm rp-3-date-proves
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (setup (dr-date-range-setup (a7-ci-attribute input) params))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (msg (nth 0 (a7-ci-messages input)))
         (m (a7-cm-value msg))
         (s (a7-cm-opening msg))
         (proof (dr-date-range-prove mw ec input params rng)))
    (implies (and (not (equal setup :invalid))
                  (<= mw (+ (- hi lo) 1))
                  (equal (len (a7-ci-messages input)) 1)
                  (mm-canonical-scalar s)
                  (integerp m) (<= lo m) (<= m hi)
                  (not (mm-failp gens))
                  (natp (a7-ec-plugin-index ec)) (< (a7-ec-plugin-index ec) (expt 2 16))
                  (rp-field-octets-p (a7-ec-nonce ec))
                  (rp-field-octets-p (a7-ec-env ec))
                  (rp-field-octets-p params)
                  (rp-field-octets-p (a7-attr-name (a7-ci-attribute input)))
                  (equal (a7-cm-commitment msg)
                         (mm-g1-add (mm-g1-mul (nth 0 gens) m) (mm-g1-mul (nth 1 gens) s))))
             (and (not (mm-failp proof))
                  (mm-octetsp proof)
                  (equal (len proof) (+ 36 (* 144 (integer-length (- hi lo))))))))
  :rule-classes nil
  :hints (("Goal"
           :use (rp-3-prove-is-gen
                 rp-3-date-args
                 (:instance rp-3-length-proof
                            (proof (dr-date-range-prove mw ec input params rng))
                            (inst *dr-instance*) (n (- (dr3-hi) (dr3-lo)))
                            (v (- (dr3-m) (dr3-lo))) (s (dr3-s)) (binding (dr3-binding))))
           :in-theory (theory 'minimal-theory))))

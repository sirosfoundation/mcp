; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-10, non-vacuity of its hypotheses with the honest prover; DR-TOP, non-vacuity part 2: the
; BBS pair of DR-TOP's hypothesis a3b-transcript-pairs-p (a7/envelope/verifier.lisp).
; TS 119 476-2 Annex A: ProofGen (A.5.5.4), CoreProofGen (A.5.6.4), ProofInit (A.5.7.2),
; ProofFinalize (A.5.7.3), ProofVerify (A.5.5.5) and ProofVerifyInit (A.5.7.4), SHA-256 suite,
; over the one curve model (G-1).
;
; The honest prover rewound: ProofGen's computation with the same inputs and randomness up to
; and including ProofInit, then ProofFinalize at a second challenge c' instead of
; ProofChallengeCalculate's c. Special soundness (CD-10) needs two such transcripts; this book
; shows that the honest prover produces them, so the BBS conjuncts of a3b-transcript-pairs-p
; are satisfiable.
;
; Definitions:
;  cd10-core-prover-state, cd10-prover-state  the values CoreProofGen holds after ProofInit, on
;      CoreProofGen's and on ProofGen's arguments: (init_res, e, random_scalars,
;      undisclosed_messages, commitments, commitment_rands, s_tildes), as cd7-core-proof-gen
;      computes them;
;  cd10-finalize-at (pstate, c)  ProofFinalize(init_res, c, e, random_scalars,
;      undisclosed_messages, commitments, commitment_rands, s_tildes) on that state;
;  cd10-rewound-proof (..., c2)  cd10-finalize-at of ProofGen's state at C2 (the same ProofInit);
;  cd10-zero-of (a, b)  -a * inverse(b) mod r: the only challenge x with a + b x = 0 (mod r)
;      when b != 0 (mod r); cd10-zeros-of on vectors;
;  cd10-bad-list, cd10-bad-challenges  one such value per response of ProofFinalize: e_hat =
;      e~ + e c, r1_hat = r1~ - r1 c, r3_hat = r3~ - inverse(r2) c, m_hats[k] = m~[k] + m[k] c,
;      s_hats[b] = s~[b] + commitment_rands[b] c;
;  cd10-first-free (x, n, list)  the least of x, ..., x + n not in LIST (x + n if none);
;  cd10-second-challenge-of, cd10-second-challenge  the least integer >= 1 that is neither
;      ProofGen's challenge c nor a bad value: an explicit c'.
;
; Theorems (each needs only that ProofGen returned a proof, neither INVALID nor ABORT; the
; randomness RNG and precomputed_rands are arbitrary):
;  cd10-witness  ProofGen's proof and cd10-rewound-proof at cd10-second-challenge satisfy
;      CD-10's hypotheses as a3b-transcript-pairs-p states them, on CD-9 (b)'s ProofVerify inputs
;      (PK, header, ph, select(messages, disclosed_indexes), compute_commitments of
;      add_zkp_info, message_types, message_disclosures): cd10-checks-and-pairing for both,
;      equal cd10-init-res, different challenges;
;  cd10-rewound-pair  the same for every c2 != c at which the rewound ProofFinalize does not
;      return INVALID (and the rewound proof's challenge is c2);
;  cd10-second-challenge-good  c' = cd10-second-challenge is an integer in [1, r - 1], c' != c,
;      c' is no bad value, and the rewound ProofFinalize does not return INVALID at c';
;  cd10-len-of-bad-list  the bad list has 3 + U + N values (one per response);
;  cd10-first-free-free, cd10-first-free-range  pigeonhole: with at most n excluded values the
;      result is in [x, x + n] and not excluded;
;  cd10-zero-of-unique, cd10-plus-response-nonzero, cd10-minus-response-nonzero,
;      cd10-m-responses-nonzero  a + b x (mod r) is zero only at x = cd10-zero-of(a, b) when
;      b != 0 (mod r), and equals a + b c (mod r) when b = 0 (mod r);
;  cd10-finalize-second, cd10-second-challenge-of-good  ProofFinalize with fixed values succeeds
;      at every challenge in [1, r - 1] outside the bad list once it succeeded at one challenge;
;  cd10-core-verify-init-at, cd10-init-res-of-finalize-at  ProofVerifyInit on the proof of
;      cd10-finalize-at at any challenge that ProofFinalize accepts returns the state's init_res
;      (Recompute is independent of the challenge: g1-recompute-of-proof-init);
;  cd10-proof-gen-is-finalize-at  ProofGen's proof is cd10-finalize-at of its state at the
;      proof's challenge.
;
; Counting (cd10-second-challenge-good): a response a + b c (mod r) with b != 0 (mod r) is zero
; for exactly one c; with b = 0 (mod r) it does not depend on c and is nonzero, since ProofGen's
; own proof passed proof_to_octets (A.6.2.4.5: no scalar is zero). So at most 4 + U + N values
; are excluded (U, N <= 2^64 - 2, the bounds of ProofFinalize's input checks), and the least
; integer >= 1 outside them is below 6 + 2^65 < r.
;
; Proof. ProofGen's proof passes ProofVerify (CD-9 (b)), hence cd10-checks-and-pairing
; (cd10-proof-verify-is-checks-and-pairing). Both proofs parse to ProofFinalize's tuples
; (cd7-proof-finalize-parses), which have the same A_bar, B_bar (ProofInit's), the same number
; of m_hats, N and commitments, so the checks and the pairing check carry over; ProofVerifyInit
; recomputes ProofInit's init_res from either tuple (cd7-proof-verify-init-value and
; g1-recompute-of-proof-init, for any challenge); the challenges are c and c' != c. Several
; lemmas of cd9/proof-verify.lisp that are local there are restated here (cd10w-*).

(in-package "ETSI-CD")

(include-book "extraction")
(include-book "../cd9/proof-verify")

;; =============================================================================================
;; 1. Pigeonhole: the least integer of [x, x + n] outside a list of at most n values
;; =============================================================================================

(defun cd10-first-free (x n excluded)
  (declare (xargs :measure (nfix n)))
  (cond ((zp n) x)
        ((not (member-equal x excluded)) x)
        (t (cd10-first-free (+ 1 x) (- n 1) excluded))))

(local
 (defun cd10-all-in (x n excluded)
   (declare (xargs :measure (nfix n)))
   (and (member-equal x excluded)
        (or (zp n)
            (cd10-all-in (+ 1 x) (- n 1) excluded)))))

(local
 (defthm cd10-all-in-of-first-free
   (implies (member-equal (cd10-first-free x n excluded) excluded)
            (cd10-all-in x n excluded))))

(local
 (defthm cd10-len-remove-equal
   (implies (member-equal x l)
            (< (len (remove-equal x l)) (len l)))
   :rule-classes :linear))

(local
 (defthm cd10-len-remove-equal-weak
   (<= (len (remove-equal x l)) (len l))
   :rule-classes :linear))

(local
 (defthm cd10-all-in-remove
   (implies (and (cd10-all-in y n excluded)
                 (rationalp x) (rationalp y)
                 (< x y))
            (cd10-all-in y n (remove-equal x excluded)))))

(local
 (defun cd10-all-in-ind (x n excluded)
   (declare (xargs :measure (nfix n)))
   (if (zp n)
       (list x excluded)
     (cd10-all-in-ind (+ 1 x) (- n 1) (remove-equal x excluded)))))

(local
 (defthm cd10-all-in-len
   (implies (and (cd10-all-in x n excluded)
                 (natp n) (rationalp x))
            (< n (len excluded)))
   :rule-classes nil
   :hints (("Goal" :induct (cd10-all-in-ind x n excluded)))))

(defthm cd10-first-free-free
  (implies (and (<= (len excluded) n) (natp n) (rationalp x))
           (not (member-equal (cd10-first-free x n excluded) excluded)))
  :hints (("Goal" :use (cd10-all-in-of-first-free cd10-all-in-len)
           :in-theory (disable cd10-all-in-of-first-free))))

(defthm cd10-first-free-range
  (implies (and (natp n) (integerp x))
           (and (integerp (cd10-first-free x n excluded))
                (<= x (cd10-first-free x n excluded))
                (<= (cd10-first-free x n excluded) (+ x n)))))

;; =============================================================================================
;; 2. A response a + b c (mod r) is zero for at most one challenge c
;; =============================================================================================

(defun cd10-zero-of (a b)
  (mod (* (- (ifix a)) (mm-inverse b)) *mm-r*))

(encapsulate
  ()
  (local (include-book "kestrel/arithmetic-light/mod" :dir :system))
  (local (include-book "kestrel/arithmetic-light/times" :dir :system))

  (local
   (defthm step3a
     (implies (and (integerp a) (integerp y) (equal (mod y *mm-r*) 0))
              (equal (mod (+ a y) *mm-r*) (mod a *mm-r*)))
     :hints (("Goal" :use (:instance acl2::mod-of-+-of-mod-arg2 (x1 a) (x2 y) (y *mm-r*))
              :in-theory (disable acl2::mod-of-+-of-mod-arg2)))))

  (defthm cd10-mod-affine-when-zero-coefficient
    (implies (and (integerp a) (integerp b) (integerp x)
                  (equal (mod b *mm-r*) 0))
             (equal (mod (+ a (* b x)) *mm-r*) (mod a *mm-r*)))
    :rule-classes nil
    :hints (("Goal" :use ((:instance acl2::mod-of-*-of-mod-2 (x x) (x1 b) (z *mm-r*))
                          (:instance step3a (y (* b x))))
             :in-theory (disable acl2::mod-of-*-of-mod-2 step3a)))))

(encapsulate
  ()
  (local (include-book "arithmetic-5/top" :dir :system))

  (local
   (defthm step1
     (implies (and (integerp y) (integerp i) (equal (mod y *mm-r*) 0))
              (equal (mod (* y i) *mm-r*) 0))))

  (local
   (defthm step0
     (implies (and (integerp y) (integerp x))
              (equal (mod (* (mod y *mm-r*) x) *mm-r*)
                     (mod (* y x) *mm-r*)))))

  (local
   (defthm step0b
     (implies (and (integerp b) (integerp i) (integerp x)
                   (equal (mod (* b i) *mm-r*) 1))
              (equal (mod (* b i x) *mm-r*) (mod x *mm-r*)))
     :hints (("Goal" :use (:instance step0 (y (* b i)))
              :in-theory (disable step0)))))

  (local
   (defthm step2
     (implies (and (integerp a) (integerp b) (integerp x) (integerp i)
                   (equal (mod (* b i) *mm-r*) 1))
              (equal (mod (* (+ a (* b x)) i) *mm-r*)
                     (mod (+ (* a i) x) *mm-r*)))))

  (defthm cd10-zero-of-unique
    (implies (and (integerp a) (integerp b) (integerp x)
                  (not (equal (mod b *mm-r*) 0))
                  (equal (mod (+ a (* b x)) *mm-r*) 0))
             (equal (mod x *mm-r*) (cd10-zero-of a b)))
    :rule-classes nil
    :hints (("Goal" :in-theory (e/d (mm-inverse-is-zr-inv) (step1 step2 zr-inv-correct))
             :use ((:instance zr-inv-correct (s b))
                   (:instance step1 (y (+ a (* b x))) (i (zr-inv b)))
                   (:instance step2 (i (zr-inv b)))))))
  (defthm cd10-plus-response-nonzero
    (implies (and (integerp a) (integerp b) (integerp c) (integerp x) (<= 0 x) (< x *mm-r*)
                  (not (equal (mod (+ a (* b c)) *mm-r*) 0))
                  (not (equal x (cd10-zero-of a b))))
             (not (equal (mod (+ a (* b x)) *mm-r*) 0)))
    :rule-classes nil
    :hints (("Goal" :cases ((equal (mod b *mm-r*) 0))
             :in-theory (disable cd10-zero-of))
            ("Subgoal 2" :use cd10-zero-of-unique)
            ("Subgoal 1" :use (cd10-mod-affine-when-zero-coefficient
                                (:instance cd10-mod-affine-when-zero-coefficient (x c))))))

  (local
   (defthm step4
     (implies (and (integerp a) (integerp b) (integerp x))
              (equal (+ a (* (- b) x)) (- a (* b x))))))

  (defthm cd10-minus-response-nonzero
    (implies (and (integerp a) (integerp b) (integerp c) (integerp x) (<= 0 x) (< x *mm-r*)
                  (not (equal (mod (- a (* b c)) *mm-r*) 0))
                  (not (equal x (cd10-zero-of a (- b)))))
             (not (equal (mod (- a (* b x)) *mm-r*) 0)))
    :rule-classes nil
    :hints (("Goal" :use ((:instance cd10-plus-response-nonzero (b (- b)))
                          (:instance step4 (x c))
                          step4)
             :in-theory (theory 'minimal-theory)))))

(defun cd10-zeros-of (tildes xs)
  (if (endp xs)
      nil
    (cons (cd10-zero-of (car tildes) (car xs))
          (cd10-zeros-of (cdr tildes) (cdr xs)))))

(defthm cd10-len-zeros-of
  (equal (len (cd10-zeros-of tildes xs)) (len xs)))

(defthm cd10-m-responses-nonzero
  (implies (and (integer-listp tildes) (integer-listp xs) (<= (len xs) (len tildes))
                (integerp c) (integerp x) (<= 0 x) (< x *mm-r*)
                (not (member-equal 0 (m-responses tildes xs c)))
                (not (member-equal x (cd10-zeros-of tildes xs))))
           (not (member-equal 0 (m-responses tildes xs x))))
  :rule-classes nil
  :hints (("Goal" :induct (m-responses tildes xs x)
           :in-theory (disable cd10-zero-of))
          ("Subgoal *1/2" :use (:instance cd10-plus-response-nonzero
                                          (a (car tildes)) (b (car xs))))))

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; =============================================================================================
;; 3. ProofVerifyInit (A.5.7.4) on ProofFinalize's proof (A.5.7.3) of ProofInit's values
;;    (A.5.7.2) recomputes init_res, whatever the challenge
;; =============================================================================================

(local
 (defthm cd10w-proof-init-body-shape
   (let ((init-res (cd7-proof-init-body p1 q1 msg-generators domain messages
                                        undisclosed-indexes commitment-indexes a e
                                        random-scalars s-tildes commitment-gens)))
     (implies (not (mm-failp init-res))
              (and (true-listp init-res)
                   (equal (len init-res) 7)
                   (equal (nth 5 init-res) domain)
                   (not (mm-failp commitment-gens)))))
   :rule-classes nil))

(local
 (defthm cd10w-proof-init-body-as-list
   (let ((init-res (cd7-proof-init-body p1 q1 msg-generators domain messages
                                        undisclosed-indexes commitment-indexes a e
                                        random-scalars s-tildes commitment-gens)))
     (implies (not (mm-failp init-res))
              (equal (list (nth 0 init-res) (nth 1 init-res) (nth 2 init-res)
                           (nth 3 init-res) (nth 4 init-res) domain (nth 6 init-res))
                     init-res)))
   :rule-classes nil))

(local
 (defthm cd10w-commitment-generators-points
   (implies (not (mm-failp (mm-commitment-generators api-id)))
            (and (mm-g1p (nth 0 (mm-commitment-generators api-id)))
                 (mm-g1p (nth 1 (mm-commitment-generators api-id)))))
   :hints (("Goal" :use (:instance cd7-create-generators-valid
                                   (l 1) (api-id (append (mm-ascii "COM_DIS_") api-id)))
            :in-theory (e/d (mm-valid-generators) (mm-create-generators (:e mm-ascii)))))))

(local
 (defthm cd10w-valid-scalars-of-select
   (implies (and (mm-valid-scalars m)
                 (m-index-listp i (len m)))
            (mm-valid-scalars (mm-select m i)))
   :hints (("Goal" :in-theory (enable mm-select)))))

(local
 (defthm cd10w-valid-message-vector-of-select
   (implies (and (mm-valid-message-vector m)
                 (mm-valid-indexes i (len m)))
            (mm-valid-message-vector (mm-select m i)))
   :hints (("Goal" :in-theory (enable mm-valid-message-vector)
            :use (:instance mm-valid-indexes-len (idx i) (l (len m)))))))

(local
 (defthm cd10w-plus-cancel
   (equal (+ x (- x) y) (fix y))))

(local
 (defthm cd10w-finalize-valid
   (implies (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
            (and (valid-proof-tuple (cd7-finalize-tuple init-res c e rs um cm cr st))
                 (integerp c) (< 0 c) (< c *mm-r*)))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable cd7-finalize-tuple valid-proof-tuple)))))

(local
 (defmacro cd10w-v (x)
   `(let* ((l (len messages))
           (q1 (nth 0 generators))
           (msg-generators (mm-slice generators 1 l))
           (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
           (cg (mm-commitment-generators *mm-api-id*))
           (undisclosed-indexes (mm-complement disclosed-indexes l))
           (init-res (cd7-proof-init-body (mm-g1-p1) q1 msg-generators domain messages
                                          undisclosed-indexes commitment-indexes a e
                                          random-scalars s-tildes cg))
           (commitments (mm-compute-commitments-loop (mm-select messages commitment-indexes)
                                                     commitment-rands (nth 0 cg) (nth 1 cg)))
           (proof (cd7-proof-finalize init-res cc e random-scalars
                                      (mm-select messages undisclosed-indexes)
                                      commitments commitment-rands s-tildes)))
      (declare (ignorable l q1 msg-generators domain cg undisclosed-indexes init-res
                          commitments proof))
      ,x)))

(local
 (defthm cd10w-proof-verify-init-of-finalize
   (let* ((l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
          (cg (mm-commitment-generators *mm-api-id*))
          (undisclosed-indexes (mm-complement disclosed-indexes l))
          (init-res (cd7-proof-init-body (mm-g1-p1) q1 msg-generators domain messages
                                         undisclosed-indexes commitment-indexes a e
                                         random-scalars s-tildes cg))
          (commitments (mm-compute-commitments-loop (mm-select messages commitment-indexes)
                                                    commitment-rands (nth 0 cg) (nth 1 cg)))
          (proof (cd7-proof-finalize init-res cc e random-scalars
                                     (mm-select messages undisclosed-indexes)
                                     commitments commitment-rands s-tildes)))
     (implies (and (not (equal proof :invalid))
                   (not (mm-failp init-res))
                   (not (mm-failp domain))
                   (not (mm-failp commitments))
                   (true-listp messages)
                   (mm-valid-message-vector messages)
                   (mm-valid-generators generators l)
                   (mm-valid-indexes disclosed-indexes l)
                   (mm-valid-indexes commitment-indexes l)
                   (mm-disjoint disclosed-indexes commitment-indexes)
                   (integer-listp random-scalars)
                   (equal (len random-scalars) (+ 5 (len undisclosed-indexes)))
                   (not (equal (mod (nth 1 random-scalars) *mm-r*) 0))
                   (integer-listp s-tildes)
                   (equal (len s-tildes) (len commitment-indexes))
                   (integer-listp commitment-rands)
                   (equal (len commitment-rands) (len commitment-indexes))
                   (integerp e))
              (equal (cd7-proof-verify-init pk (octets-to-proof proof) generators header
                                            (mm-select messages disclosed-indexes)
                                            disclosed-indexes commitment-indexes *mm-api-id*)
                     init-res)))
   :rule-classes nil
   :hints (("Goal"
            :do-not-induct t
            :use ((:instance cd7-proof-verify-init-value
                             (pr (octets-to-proof (cd10w-v proof)))
                             (disclosed-messages (mm-select messages disclosed-indexes))
                             (api-id *mm-api-id*))
                  (:instance g1-recompute-of-proof-init
                             (p1 (mm-g1-p1)) (q1 (cd10w-v q1))
                             (msg-generators (cd10w-v msg-generators))
                             (domain (cd10w-v domain)) (l (len messages))
                             (commitment-gens (cd10w-v cg)) (c cc))
                  (:instance cd10w-proof-init-body-shape
                             (p1 (mm-g1-p1)) (q1 (cd10w-v q1))
                             (msg-generators (cd10w-v msg-generators))
                             (domain (cd10w-v domain))
                             (undisclosed-indexes (cd10w-v undisclosed-indexes))
                             (commitment-gens (cd10w-v cg)))
                  (:instance cd10w-proof-init-body-as-list
                             (p1 (mm-g1-p1)) (q1 (cd10w-v q1))
                             (msg-generators (cd10w-v msg-generators))
                             (domain (cd10w-v domain))
                             (undisclosed-indexes (cd10w-v undisclosed-indexes))
                             (commitment-gens (cd10w-v cg)))
                  (:instance cd10w-commitment-generators-points (api-id *mm-api-id*))
                  (:instance cd10w-finalize-valid
                             (init-res (cd10w-v init-res)) (c cc) (rs random-scalars)
                             (um (mm-select messages (cd10w-v undisclosed-indexes)))
                             (cm (cd10w-v commitments)) (cr commitment-rands) (st s-tildes)))
            :in-theory (disable cd7-proof-verify-init cd7-recompute cd7-proof-init-body
                                octets-to-proof cd7-proof-finalize valid-proof-tuple
                                proof-challenge-octets mm-hash-to-scalar mm-calculate-domain
                                mm-commitment-generators (:e mm-commitment-generators)
                                mm-octets-to-pubkey mm-complement mm-select
                                mm-compute-commitments-loop
                                g1-lc-meta-correct g1-algebra-rules cd7-pairing-ok
                                mm-1-octets-to-pubkey-extra-rejections
                                mm-core-sign-a mm-core-sign-b mm-core-sign-e
                                mm-core-sign-domain mm-add-dot-is-bbs12-sum
                                cd7-proof-verify-init-value)))))

;; =============================================================================================
;; 4. The prover state of CoreProofGen (A.5.6.4) after ProofInit
;; =============================================================================================

;; Lemmas of cd9/proof-verify.lisp that are local there, restated.
(local
 (defthm cd10w-core-proof-gen-success
   (cd9-prover-values
    (let ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                   commitment-indexes precomputed-rands api-id rng)))
      (implies (not (mm-failp res))
               (and (mm-valid-message-vector messages)
                    (mm-valid-generators generators l)
                    (mm-valid-indexes disclosed-indexes l)
                    (mm-valid-indexes commitment-indexes l)
                    (mm-disjoint disclosed-indexes commitment-indexes)
                    (equal (mm-core-verify pk signature generators header messages api-id)
                           :valid)
                    (not (mm-failp commitments))
                    (not (equal signature-result :invalid))
                    (not (equal (nth 0 random-scalars) 0))
                    (not (equal (nth 1 random-scalars) 0))
                    (not (mm-failp init-res))
                    (not (mm-failp c))
                    (not (equal c 0))
                    (not (equal proof :invalid))
                    (equal res (list proof (list committed-messages commitment-rands)))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable mm-core-verify mm-compute-commitments
                                       mm-octets-to-signature cd7-proof-init
                                       cd7-proof-challenge-calculate cd7-proof-finalize
                                       mm-calculate-random-scalars mm-complement mm-select
                                       mm-valid-generators mm-valid-indexes
                                       mm-valid-message-vector)))))

(local
 (defthm cd10w-proof-init-success
   (let* ((init-res (cd7-proof-init pk signature generators random-scalars header messages
                                    undisclosed-indexes commitment-indexes s-tildes api-id))
          (l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (body (cd7-proof-init-body (mm-g1-p1) q1 msg-generators domain messages
                                     undisclosed-indexes commitment-indexes
                                     (nth 0 signature) (nth 1 signature)
                                     random-scalars s-tildes
                                     (mm-commitment-generators api-id))))
     (implies (not (mm-failp init-res))
              (and (not (mm-failp domain))
                   (not (mm-failp body))
                   (equal init-res body)
                   (integerp (nth 1 signature)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable cd7-proof-init-body mm-calculate-domain
                                       mm-commitment-generators (:e mm-commitment-generators)
                                       mm-valid-generators mm-valid-indexes
                                       mm-valid-message-vector mm-slice)))))

(local
 (defthm cd10w-len-of-calculate-random-scalars
   (equal (len (mm-calculate-random-scalars count random-octets))
          (nfix count))))

(local
 (defthm cd10w-valid-scalars-of-calculate-random-scalars
   (mm-valid-scalars (mm-calculate-random-scalars count random-octets))))

(local
 (defthm cd10w-integer-listp-of-calculate-random-scalars
   (integer-listp (mm-calculate-random-scalars count random-octets))))

(local
 (defthm cd10w-compute-commitments-loop-of-true-list-fix
   (equal (mm-compute-commitments-loop scalars (true-list-fix rands) y0 y1)
          (mm-compute-commitments-loop scalars rands y0 y1))))

(local
 (defthm cd10w-m-responses-of-true-list-fix
   (equal (m-responses tildes (true-list-fix xs) c)
          (m-responses tildes xs c))))

(local
 (defthm cd10w-finalize-tuple-of-true-list-fix
   (equal (cd7-finalize-tuple init-res challenge e-value random-scalars undisclosed-messages
                              commitments (true-list-fix commitment-rands) s-tildes)
          (cd7-finalize-tuple init-res challenge e-value random-scalars undisclosed-messages
                              commitments commitment-rands s-tildes))))

(local
 (defthm cd10w-mm-valid-scalars-of-true-list-fix
   (equal (mm-valid-scalars (true-list-fix x))
          (mm-valid-scalars x))))

(local
 (defthm cd10w-proof-finalize-of-true-list-fix
   (equal (cd7-proof-finalize init-res challenge e-value random-scalars undisclosed-messages
                              commitments (true-list-fix commitment-rands) s-tildes)
          (cd7-proof-finalize init-res challenge e-value random-scalars undisclosed-messages
                              commitments commitment-rands s-tildes))
   :hints (("Goal" :in-theory (disable cd7-finalize-tuple proof-to-octets)))))

(local
 (defthm cd10w-integer-listp-of-true-list-fix
   (implies (mm-valid-scalars x)
            (integer-listp (true-list-fix x)))))

(local
 (defthm cd10w-compute-commitments-success
   (let ((commitments (mm-compute-commitments committed-scalars commitment-rands api-id))
         (cg (mm-commitment-generators api-id)))
     (implies (not (mm-failp commitments))
              (and (equal (len commitment-rands) (len committed-scalars))
                   (mm-valid-scalars commitment-rands)
                   (not (mm-failp cg))
                   (equal commitments
                          (mm-compute-commitments-loop committed-scalars commitment-rands
                                                       (nth 0 cg) (nth 1 cg))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable mm-commitment-generators (:e mm-commitment-generators)
                                       mm-compute-commitments-loop)))))

;; The prover state: (init_res, e, random_scalars, undisclosed_messages, commitments,
;; commitment_rands, s_tildes) as CoreProofGen (A.5.6.4) computes them with RNG, and
;; ProofFinalize (A.5.7.3) on it at a challenge.
(defun cd10-core-prover-state (pk signature generators header messages disclosed-indexes
                                  commitment-indexes precomputed-rands api-id rng)
  (let* ((l (len messages))
         (n (len commitment-indexes))
         (committed-messages (mm-select messages commitment-indexes))
         (commitment-rands (if (eq precomputed-rands :none)
                               (mm-calculate-random-scalars n (nth 0 rng))
                             precomputed-rands))
         (commitments (mm-compute-commitments committed-messages commitment-rands api-id))
         (signature-result (mm-octets-to-signature signature))
         (e (nth 1 signature-result))
         (undisclosed-indexes (mm-complement disclosed-indexes l))
         (u (len undisclosed-indexes))
         (undisclosed-messages (mm-select messages undisclosed-indexes))
         (random-scalars (mm-calculate-random-scalars (+ 5 u) (nth 1 rng)))
         (s-tildes (mm-calculate-random-scalars n (nth 2 rng)))
         (init-res (cd7-proof-init pk signature-result generators random-scalars header
                                   messages undisclosed-indexes commitment-indexes s-tildes
                                   api-id)))
    (list init-res e random-scalars undisclosed-messages commitments commitment-rands
          s-tildes)))

(defun cd10-finalize-at (pstate challenge)
  (cd7-proof-finalize (nth 0 pstate) challenge (nth 1 pstate) (nth 2 pstate) (nth 3 pstate)
                      (nth 4 pstate) (nth 5 pstate) (nth 6 pstate)))

;; The same with init_res and the commitments as named values, and the openings any vector of
;; scalars (read through true-list-fix).
(local
 (defthm cd10w-proof-verify-init-of-values
   (let* ((l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
          (cg (mm-commitment-generators *mm-api-id*))
          (undisclosed-indexes (mm-complement disclosed-indexes l)))
     (implies (and (equal init-res
                          (cd7-proof-init-body (mm-g1-p1) q1 msg-generators domain messages
                                               undisclosed-indexes commitment-indexes a e
                                               random-scalars s-tildes cg))
                   (not (mm-failp init-res))
                   (equal commitments
                          (mm-compute-commitments-loop (mm-select messages commitment-indexes)
                                                       commitment-rands (nth 0 cg) (nth 1 cg)))
                   (not (mm-failp commitments))
                   (not (equal (cd7-proof-finalize init-res cc e random-scalars
                                                   (mm-select messages undisclosed-indexes)
                                                   commitments commitment-rands s-tildes)
                               :invalid))
                   (not (mm-failp domain))
                   (true-listp messages)
                   (mm-valid-message-vector messages)
                   (mm-valid-generators generators l)
                   (mm-valid-indexes disclosed-indexes l)
                   (mm-valid-indexes commitment-indexes l)
                   (mm-disjoint disclosed-indexes commitment-indexes)
                   (integer-listp random-scalars)
                   (equal (len random-scalars) (+ 5 (len undisclosed-indexes)))
                   (not (equal (mod (nth 1 random-scalars) *mm-r*) 0))
                   (integer-listp s-tildes)
                   (equal (len s-tildes) (len commitment-indexes))
                   (mm-valid-scalars commitment-rands)
                   (equal (len commitment-rands) (len commitment-indexes))
                   (integerp e))
              (equal (cd7-proof-verify-init pk
                                            (octets-to-proof
                                             (cd7-proof-finalize
                                              init-res cc e random-scalars
                                              (mm-select messages undisclosed-indexes)
                                              commitments commitment-rands s-tildes))
                                            generators header
                                            (mm-select messages disclosed-indexes)
                                            disclosed-indexes commitment-indexes *mm-api-id*)
                     init-res)))
   :rule-classes nil
   :hints (("Goal" :do-not-induct t
            :use ((:instance cd10w-proof-verify-init-of-finalize
                             (commitment-rands (true-list-fix commitment-rands))))
            :in-theory (disable cd7-proof-verify-init cd7-recompute cd7-proof-init-body
                                octets-to-proof cd7-proof-finalize valid-proof-tuple
                                mm-calculate-domain mm-commitment-generators
                                (:e mm-commitment-generators) mm-complement mm-select
                                mm-compute-commitments-loop mm-valid-generators
                                mm-valid-indexes mm-valid-message-vector mm-disjoint)))))

;; =============================================================================================
;; 5. ProofFinalize at a second challenge outside the bad list
;; =============================================================================================

(local
 (defthm cd10w-intersectp-of-append
   (equal (intersectp-equal (append x y) z)
          (or (intersectp-equal x z) (intersectp-equal y z)))))

(local
 (defthm cd10w-intersectp-singleton
   (iff (intersectp-equal x (list a))
        (member-equal a x))))

(local
 (defthm cd10w-member-of-append
   (iff (member-equal a (append x y))
        (or (member-equal a x) (member-equal a y)))))

;; The challenges at which a response of ProofFinalize (A.5.7.3) is 0 mod r, for the values
;; ProofFinalize receives: e_hat = e~ + e c, r1_hat = r1~ - r1 c, r3_hat = r3~ - r3 c
;; (r3 = inverse(r2)), m_hats[k] = m~[k] + m[k] c, s_hats[b] = s~[b] + rand[b] c.
(defun cd10-bad-list (e-value random-scalars undisclosed-messages commitment-rands s-tildes)
  (let ((u (len undisclosed-messages)))
    (append (list (cd10-zero-of (nth 2 random-scalars) e-value)
                  (cd10-zero-of (nth 3 random-scalars) (- (nth 0 random-scalars)))
                  (cd10-zero-of (nth 4 random-scalars) (- (mm-inverse (nth 1 random-scalars)))))
            (cd10-zeros-of (mm-slice random-scalars 5 (+ u 4)) undisclosed-messages)
            (cd10-zeros-of s-tildes commitment-rands))))

(local
 (defthm cd10w-m-responses-of-true-list-fix-tildes
   (equal (m-responses (true-list-fix tildes) xs c)
          (m-responses tildes xs c))))

(local
 (defthm cd10w-integer-listp-of-true-list-fix-2
   (implies (mm-valid-scalars x)
            (integer-listp (true-list-fix x)))))

(local
 (defthm cd10w-valid-scalars-of-m-responses-int
   (implies (and (integer-listp tildes) (integer-listp xs) (<= (len xs) (len tildes))
                 (integerp c))
            (valid-scalars (m-responses tildes xs c)))))

(local
 (defthm cd10w-valid-scalars-of-m-responses
   (implies (and (mm-valid-scalars tildes) (mm-valid-scalars xs) (<= (len xs) (len tildes))
                 (integerp c))
            (valid-scalars (m-responses tildes xs c)))
   :hints (("Goal" :use (:instance cd10w-valid-scalars-of-m-responses-int
                                   (tildes (true-list-fix tildes)) (xs (true-list-fix xs)))
            :in-theory (disable cd10w-valid-scalars-of-m-responses-int m-responses)))))

(local
 (defthm cd10w-proof-to-octets-of-valid
   (implies (valid-proof-tuple p)
            (not (equal (proof-to-octets p) :invalid)))
   :hints (("Goal" :in-theory (disable valid-proof-tuple serialize i2osp)))))

;; A valid proof tuple has nonzero responses.
(local
 (defthm cd10w-valid-proof-tuple-nonzero
   (implies (valid-proof-tuple (list a b d e r1 r3 ms n cm ss c))
            (and (not (equal e 0)) (not (equal r1 0)) (not (equal r3 0))
                 (not (member-equal 0 ms)) (not (member-equal 0 ss))))
   :rule-classes nil))

;; The tuple stays valid when the responses and the challenge are replaced by canonical,
;; nonzero values of the same shape (A.6.2.4.5).
(local
 (defthm cd10w-valid-proof-tuple-swap
   (implies (and (valid-proof-tuple (list a b d e r1 r3 ms n cm ss c))
                 (canonical-scalar e2) (not (equal e2 0))
                 (canonical-scalar r12) (not (equal r12 0))
                 (canonical-scalar r32) (not (equal r32 0))
                 (canonical-scalar c2) (not (equal c2 0))
                 (true-listp ms2) (equal (len ms2) (len ms))
                 (valid-scalars ms2) (not (member-equal 0 ms2))
                 (true-listp ss2) (equal (len ss2) (len ss))
                 (valid-scalars ss2) (not (member-equal 0 ss2)))
            (valid-proof-tuple (list a b d e2 r12 r32 ms2 n cm ss2 c2)))
   :rule-classes nil))

(local
 (defthm cd10w-true-listp-of-m-responses
   (true-listp (m-responses tildes xs c))))

(local
 (defthm cd10w-mm-slice-of-true-list-fix
   (equal (mm-slice (true-list-fix x) a b)
          (mm-slice x a b))
   :hints (("Goal" :in-theory (enable mm-slice)))))

(local
 (defthm cd10w-valid-scalars-of-m-responses-2
   (implies (and (integer-listp (true-list-fix tildes)) (integer-listp (true-list-fix xs))
                 (<= (len xs) (len tildes)) (integerp c))
            (valid-scalars (m-responses tildes xs c)))
   :hints (("Goal" :use (:instance cd10w-valid-scalars-of-m-responses-int
                                   (tildes (true-list-fix tildes)) (xs (true-list-fix xs)))
            :in-theory (disable cd10w-valid-scalars-of-m-responses-int m-responses)))))

;; ProofFinalize's checks read the challenge only for its range.
(local
 (defthm cd10w-zeros-of-true-list-fix-xs
   (equal (cd10-zeros-of tildes (true-list-fix xs))
          (cd10-zeros-of tildes xs))))

(local
 (defthm cd10w-zeros-of-true-list-fix-tildes
   (equal (cd10-zeros-of (true-list-fix tildes) xs)
          (cd10-zeros-of tildes xs))))

(local
 (defthm cd10w-finalize-other-challenge
   (implies (and (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
                 (integerp cx) (< 0 cx) (< cx *mm-r*)
                 (valid-proof-tuple (cd7-finalize-tuple init-res cx e rs um cm cr st)))
            (not (equal (cd7-proof-finalize init-res cx e rs um cm cr st) :invalid)))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable cd7-finalize-tuple valid-proof-tuple
                                       mm-valid-message-vector mm-valid-scalars)))))

;; The integers the responses are computed from, and the lengths ProofFinalize checked.
(local
 (defthm cd10w-finalize-integers
   (implies (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
            (and (integerp e) (integerp c)
                 (integerp (nth 0 rs)) (integerp (nth 1 rs)) (integerp (nth 2 rs))
                 (integerp (nth 3 rs)) (integerp (nth 4 rs))
                 (integerp (mm-inverse (nth 1 rs)))
                 (integer-listp (mm-slice rs 5 (+ (len um) 4)))
                 (equal (len (mm-slice rs 5 (+ (len um) 4))) (len um))
                 (integer-listp (true-list-fix rs))
                 (equal (len rs) (+ 5 (len um)))
                 (integer-listp (true-list-fix um))
                 (integer-listp (true-list-fix cr))
                 (integer-listp (true-list-fix st))
                 (equal (len cr) (len cm))
                 (equal (len st) (len cm))
                 (<= (len cm) (len um))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-inverse-is-zr-inv)
                                   (cd7-finalize-tuple valid-proof-tuple proof-to-octets))
            :use ((:instance integer-listp-of-mm-slice-tildes
                             (x (true-list-fix rs)) (u (len um))))))))

(local
 (defthm cd10w-responses-at-c-nonzero
   (implies (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
            (and (not (equal (mod (+ (nth 2 rs) (* e c)) *mm-r*) 0))
                 (not (equal (mod (- (nth 3 rs) (* (nth 0 rs) c)) *mm-r*) 0))
                 (not (equal (mod (- (nth 4 rs) (* (mm-inverse (nth 1 rs)) c)) *mm-r*) 0))
                 (not (member-equal 0 (m-responses (mm-slice rs 5 (+ (len um) 4)) um c)))
                 (not (member-equal 0 (m-responses st cr c)))))
   :rule-classes nil
   :hints (("Goal" :use (cd10w-finalize-valid
                         (:instance cd10w-valid-proof-tuple-nonzero
                             (a (nth 0 init-res)) (b (nth 1 init-res)) (d (nth 2 init-res))
                             (e (mod (+ (nth 2 rs) (* e c)) *mm-r*))
                             (r1 (mod (- (nth 3 rs) (* (nth 0 rs) c)) *mm-r*))
                             (r3 (mod (- (nth 4 rs) (* (mm-inverse (nth 1 rs)) c)) *mm-r*))
                             (ms (m-responses (mm-slice rs 5 (+ (len um) 4)) um c))
                             (n (len cm))
                             (ss (m-responses st cr c))))
            :in-theory (disable cd10-zero-of cd10-zeros-of m-responses mm-slice mm-inverse
                                valid-proof-tuple proof-to-octets cd7-proof-finalize)))))

(local
 (defthm cd10w-second-e-hat
   (implies (and (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
                 (integerp cx) (<= 0 cx) (< cx *mm-r*)
                 (not (member-equal cx (cd10-bad-list e rs um cr st))))
            (not (equal (mod (+ (nth 2 rs) (* e cx)) *mm-r*) 0)))
   :rule-classes nil
   :hints (("Goal" :use (cd10w-finalize-integers cd10w-responses-at-c-nonzero
                         (:instance cd10-plus-response-nonzero (a (nth 2 rs)) (b e) (x cx)))
            :in-theory (disable cd10-zero-of cd10-zeros-of m-responses mm-slice mm-inverse
                                valid-proof-tuple proof-to-octets cd7-proof-finalize)))))

(local
 (defthm cd10w-second-r1-hat
   (implies (and (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
                 (integerp cx) (<= 0 cx) (< cx *mm-r*)
                 (not (member-equal cx (cd10-bad-list e rs um cr st))))
            (not (equal (mod (- (nth 3 rs) (* (nth 0 rs) cx)) *mm-r*) 0)))
   :rule-classes nil
   :hints (("Goal" :use (cd10w-finalize-integers cd10w-responses-at-c-nonzero
                         (:instance cd10-minus-response-nonzero (a (nth 3 rs)) (b (nth 0 rs)) (x cx)))
            :in-theory (disable cd10-zero-of cd10-zeros-of m-responses mm-slice mm-inverse
                                valid-proof-tuple proof-to-octets cd7-proof-finalize)))))

(local
 (defthm cd10w-second-r3-hat
   (implies (and (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
                 (integerp cx) (<= 0 cx) (< cx *mm-r*)
                 (not (member-equal cx (cd10-bad-list e rs um cr st))))
            (not (equal (mod (- (nth 4 rs) (* (mm-inverse (nth 1 rs)) cx)) *mm-r*) 0)))
   :rule-classes nil
   :hints (("Goal" :use (cd10w-finalize-integers cd10w-responses-at-c-nonzero
                         (:instance cd10-minus-response-nonzero (a (nth 4 rs)) (b (mm-inverse (nth 1 rs))) (x cx)))
            :in-theory (disable cd10-zero-of cd10-zeros-of m-responses mm-slice mm-inverse
                                valid-proof-tuple proof-to-octets cd7-proof-finalize)))))

(local
 (defthm cd10w-second-m-hats
   (implies (and (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
                 (integerp cx) (<= 0 cx) (< cx *mm-r*)
                 (not (member-equal cx (cd10-bad-list e rs um cr st))))
            (not (member-equal 0 (m-responses (mm-slice rs 5 (+ (len um) 4)) um cx))))
   :rule-classes nil
   :hints (("Goal" :use (cd10w-finalize-integers cd10w-responses-at-c-nonzero
                         (:instance cd10-m-responses-nonzero
                             (tildes (mm-slice rs 5 (+ (len um) 4)))
                             (xs (true-list-fix um)) (x cx)))
            :in-theory (disable cd10-zero-of cd10-zeros-of m-responses mm-slice mm-inverse
                                valid-proof-tuple proof-to-octets cd7-proof-finalize)))))

(local
 (defthm cd10w-second-s-hats
   (implies (and (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
                 (integerp cx) (<= 0 cx) (< cx *mm-r*)
                 (not (member-equal cx (cd10-bad-list e rs um cr st))))
            (not (member-equal 0 (m-responses st cr cx))))
   :rule-classes nil
   :hints (("Goal" :use (cd10w-finalize-integers cd10w-responses-at-c-nonzero
                         (:instance cd10-m-responses-nonzero (tildes (true-list-fix st))
                             (xs (true-list-fix cr)) (x cx)))
            :in-theory (disable cd10-zero-of cd10-zeros-of m-responses mm-slice mm-inverse
                                valid-proof-tuple proof-to-octets cd7-proof-finalize)))))

(local
 (defthm cd10w-tuple-second-valid
   (implies (and (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
                 (integerp cx) (< 0 cx) (< cx *mm-r*)
                 (not (member-equal cx (cd10-bad-list e rs um cr st))))
            (valid-proof-tuple (cd7-finalize-tuple init-res cx e rs um cm cr st)))
   :rule-classes nil
   :hints (("Goal" :do-not-induct t
            :use (cd10w-finalize-integers
                  cd10w-finalize-valid
                  cd10w-second-e-hat cd10w-second-r1-hat cd10w-second-r3-hat
                  cd10w-second-m-hats cd10w-second-s-hats
                  (:instance cd10w-valid-proof-tuple-swap
                             (a (nth 0 init-res)) (b (nth 1 init-res)) (d (nth 2 init-res))
                             (e (mod (+ (nth 2 rs) (* e c)) *mm-r*))
                             (r1 (mod (- (nth 3 rs) (* (nth 0 rs) c)) *mm-r*))
                             (r3 (mod (- (nth 4 rs) (* (mm-inverse (nth 1 rs)) c)) *mm-r*))
                             (ms (m-responses (mm-slice rs 5 (+ (len um) 4)) um c))
                             (n (len cm))
                             (ss (m-responses st cr c))
                             (e2 (mod (+ (nth 2 rs) (* e cx)) *mm-r*))
                             (r12 (mod (- (nth 3 rs) (* (nth 0 rs) cx)) *mm-r*))
                             (r32 (mod (- (nth 4 rs) (* (mm-inverse (nth 1 rs)) cx)) *mm-r*))
                             (ms2 (m-responses (mm-slice rs 5 (+ (len um) 4)) um cx))
                             (ss2 (m-responses st cr cx))
                             (c2 cx)))
            :in-theory (disable cd10-zero-of cd10-zeros-of m-responses mm-slice mm-inverse
                                valid-proof-tuple proof-to-octets cd7-proof-to-octets-valid
                                cd7-proof-finalize cd10-bad-list)))))

;; ProofFinalize with the same values succeeds at every challenge cx in [1, r - 1] outside the
;; bad list, when it succeeded at one challenge.
(defthm cd10-finalize-second
  (implies (and (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
                (integerp cx) (< 0 cx) (< cx *mm-r*)
                (not (member-equal cx (cd10-bad-list e rs um cr st))))
           (not (equal (cd7-proof-finalize init-res cx e rs um cm cr st) :invalid)))
  :rule-classes nil
  :hints (("Goal" :use (cd10w-tuple-second-valid cd10w-finalize-other-challenge)
           :in-theory (theory 'minimal-theory))))

;; =============================================================================================
;; 6. CoreProofGen (A.5.6.4): its proof, and ProofVerifyInit at any challenge
;; =============================================================================================

(deftheory cd10-witness-closed
  '(cd7-core-proof-gen cd7-proof-init cd7-proof-init-body cd7-proof-challenge-calculate
    cd7-proof-finalize cd7-proof-verify-init cd7-recompute proof-challenge-octets
    mm-hash-to-scalar mm-calculate-domain mm-commitment-generators
    (:e mm-commitment-generators) octets-to-proof mm-octets-to-pubkey mm-octets-to-signature
    mm-complement mm-select mm-compute-commitments mm-compute-commitments-loop
    mm-calculate-random-scalars mm-core-verify mm-valid-generators mm-valid-indexes
    mm-valid-message-vector mm-disjoint g1-lc-meta-correct cd7-pairing-ok
    mm-1-octets-to-pubkey-extra-rejections mm-1-octets-to-signature-extra-rejections
    mm-1-core-verify-extra-rejections mm-core-sign-a mm-core-sign-b mm-core-sign-e
    mm-core-sign-domain mm-add-dot-is-bbs12-sum))

;; The parse of ProofFinalize's proof at any challenge (cd7-proof-finalize-parses).
(local
 (defthm cd10w-finalize-parse-fields
   (let ((pr (octets-to-proof (cd7-proof-finalize init-res cx e rs um cm cr st))))
     (implies (not (equal (cd7-proof-finalize init-res cx e rs um cm cr st) :invalid))
              (and (not (equal pr :invalid))
                   (equal (nth 0 pr) (nth 0 init-res))
                   (equal (nth 1 pr) (nth 1 init-res))
                   (equal (len (nth 6 pr)) (len um))
                   (equal (nth 7 pr) (len cm))
                   (equal (nth 8 pr) cm)
                   (equal (nth 10 pr) cx))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable cd7-proof-finalize m-responses mm-slice)))))

;; CoreProofGen's proof is ProofFinalize at its challenge on the prover state.
(local
 (defthm cd10w-core-proof-gen-is-finalize-at
   (let* ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                   commitment-indexes precomputed-rands *mm-api-id* rng))
          (pstate (cd10-core-prover-state pk signature generators header messages
                                          disclosed-indexes commitment-indexes
                                          precomputed-rands *mm-api-id* rng)))
     (implies (not (mm-failp res))
              (and (equal (car res) (cd10-finalize-at pstate (cd9-pv c)))
                   (not (equal (cd10-finalize-at pstate (cd9-pv c)) :invalid))
                   (equal (nth 10 (octets-to-proof (cd10-finalize-at pstate (cd9-pv c))))
                          (cd9-pv c)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance cd10w-core-proof-gen-success (api-id *mm-api-id*))
                         (:instance cd10w-finalize-parse-fields
                                    (init-res (cd9-pv init-res)) (cx (cd9-pv c))
                                    (e (cd9-pv e)) (rs (cd9-pv random-scalars))
                                    (um (cd9-pv undisclosed-messages))
                                    (cm (cd9-pv commitments))
                                    (cr (cd9-pv commitment-rands))
                                    (st (cd9-pv s-tildes))))
            :in-theory (set-difference-theories (current-theory :here)
                                                (theory 'cd10-witness-closed))))))

(local
 (defthm cd10w-consp-of-calculate-random-scalars
   (equal (consp (mm-calculate-random-scalars count random-octets))
          (not (zp count)))))

(local
 (defthm cd10w-len-of-mm-select
   (equal (len (mm-select x i)) (len i))
   :hints (("Goal" :in-theory (enable mm-select)))))

;; ProofVerifyInit on ProofFinalize of the prover state at any challenge cx (that ProofFinalize
;; accepts) recomputes the state's init_res.
(defthm cd10-core-verify-init-at
  (let* ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                  commitment-indexes precomputed-rands *mm-api-id* rng))
         (pstate (cd10-core-prover-state pk signature generators header messages
                                         disclosed-indexes commitment-indexes
                                         precomputed-rands *mm-api-id* rng))
         (proof-x (cd10-finalize-at pstate cx)))
    (implies (and (not (mm-failp res))
                  (true-listp messages)
                  (not (equal proof-x :invalid)))
             (equal (cd7-proof-verify-init pk (octets-to-proof proof-x) generators header
                                           (mm-select messages disclosed-indexes)
                                           disclosed-indexes commitment-indexes *mm-api-id*)
                    (nth 0 pstate))))
  :rule-classes nil
  :hints (("Goal"
           :do-not-induct t
           :use ((:instance cd10w-core-proof-gen-success (api-id *mm-api-id*))
                 (:instance cd10w-proof-init-success
                            (signature (cd9-pv signature-result))
                            (random-scalars (cd9-pv random-scalars))
                            (undisclosed-indexes (cd9-pv undisclosed-indexes))
                            (s-tildes (cd9-pv s-tildes))
                            (api-id *mm-api-id*))
                 (:instance cd10w-compute-commitments-success
                            (committed-scalars (cd9-pv committed-messages))
                            (commitment-rands (cd9-pv commitment-rands))
                            (api-id *mm-api-id*))
                 (:instance cd10w-proof-verify-init-of-values
                            (a (nth 0 (cd9-pv signature-result)))
                            (e (cd9-pv e))
                            (random-scalars (cd9-pv random-scalars))
                            (s-tildes (cd9-pv s-tildes))
                            (commitment-rands (cd9-pv commitment-rands))
                            (init-res (cd9-pv init-res))
                            (commitments (cd9-pv commitments))
                            (cc cx)))
           :in-theory (set-difference-theories (current-theory :here)
                                               (theory 'cd10-witness-closed)))))

;; =============================================================================================
;; 7. The second challenge; the checks of ProofVerify read only the first message's shape
;; =============================================================================================

;; The bad list has one entry per response.
(defthm cd10-len-of-bad-list
  (implies (natp (len um))
           (equal (len (cd10-bad-list e rs um cr st))
                  (+ 3 (len um) (len cr))))
  :hints (("Goal" :in-theory (disable mm-slice))))

;; The second challenge, from the values of ProofFinalize: the least integer x >= 1 that is
;; neither the first challenge C nor in the bad list.
(defun cd10-second-challenge-of (c e rs um cr st)
  (let ((excluded (cons c (cd10-bad-list e rs um cr st))))
    (cd10-first-free 1 (len excluded) excluded)))

(local
 (defthm cd10w-finalize-bounds
   (implies (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
            (and (<= (len um) (- (expt 2 64) 2))
                 (equal (len cr) (len cm))
                 (<= (len cm) (len um))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-valid-message-vector)
                                   (cd7-finalize-tuple valid-proof-tuple proof-to-octets))))))

(defthm cd10-second-challenge-of-good
  (let ((cx (cd10-second-challenge-of c e rs um cr st)))
    (implies (not (equal (cd7-proof-finalize init-res c e rs um cm cr st) :invalid))
             (and (integerp cx) (< 0 cx) (< cx *mm-r*)
                  (not (equal cx c))
                  (not (member-equal cx (cd10-bad-list e rs um cr st)))
                  (not (equal (cd7-proof-finalize init-res cx e rs um cm cr st) :invalid)))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use (cd10w-finalize-bounds
                 (:instance cd10-first-free-free
                            (x 1)
                            (excluded (cons c (cd10-bad-list e rs um cr st)))
                            (n (len (cons c (cd10-bad-list e rs um cr st)))))
                 (:instance cd10-first-free-range
                            (x 1)
                            (excluded (cons c (cd10-bad-list e rs um cr st)))
                            (n (len (cons c (cd10-bad-list e rs um cr st)))))
                 (:instance cd10-finalize-second
                            (cx (cd10-second-challenge-of c e rs um cr st))))
           :in-theory (disable cd10-first-free cd10-bad-list cd7-proof-finalize
                               cd10-first-free-free cd10-first-free-range))))

;; cd10-checks-and-pairing reads a proof only through its parse's A_bar, B_bar, the number
;; of m_hats, N and the commitments.
(local
 (defthm cd10w-checks-and-pairing-congruence
   (let ((pr1 (octets-to-proof p1))
         (pr2 (octets-to-proof p2)))
     (implies (and (not (equal pr1 :invalid))
                   (not (equal pr2 :invalid))
                   (equal (nth 0 pr1) (nth 0 pr2))
                   (equal (nth 1 pr1) (nth 1 pr2))
                   (equal (len (nth 6 pr1)) (len (nth 6 pr2)))
                   (equal (nth 7 pr1) (nth 7 pr2))
                   (equal (nth 8 pr1) (nth 8 pr2)))
              (equal (cd10-checks-and-pairing pk p1 header ph dm cms types disclosures)
                     (cd10-checks-and-pairing pk p2 header ph dm cms types disclosures))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable octets-to-proof mm-disclosure-indexes
                                       mm-messages-to-scalars mm-create-generators
                                       (:e mm-create-generators) mm-octets-to-pubkey
                                       mm-commitment-generators (:e mm-commitment-generators)
                                       cd7-pairing-ok)))))

;; The prover's state of ProofGen after ProofInit (A.5.5.4, A.5.6.4, A.5.7.2):
;; (init_res, e, random_scalars, undisclosed_messages, commitments, commitment_rands, s_tildes).
(defun cd10-prover-state (pk signature header messages message-types message-disclosures
                             precomputed-rands rng)
  (let* ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*))
         (indexes (mm-disclosure-indexes message-disclosures (len messages)))
         (generators (mm-create-generators (+ (len messages) 1) *mm-api-id*)))
    (cd10-core-prover-state pk signature generators header message-scalars (car indexes)
                            (cadr indexes) precomputed-rands *mm-api-id* rng)))

;; The rewound prover: ProofFinalize (A.5.7.3) on the same state at the challenge C2.
(defun cd10-rewound-proof (pk signature header messages message-types message-disclosures
                              precomputed-rands rng c2)
  (cd10-finalize-at (cd10-prover-state pk signature header messages message-types
                                       message-disclosures precomputed-rands rng)
                    c2))

;; The challenges at which a response of the rewound proof is zero (one per response).
(defun cd10-bad-challenges (pstate)
  (cd10-bad-list (nth 1 pstate) (nth 2 pstate) (nth 3 pstate) (nth 5 pstate) (nth 6 pstate)))

;; A good second challenge: the least integer >= 1 that is neither ProofGen's challenge nor a
;; bad challenge.
(defun cd10-second-challenge (pk signature header ph messages message-types message-disclosures
                                 precomputed-rands rng)
  (let* ((proof (car (cd7-proof-gen pk signature header ph messages message-types
                                    message-disclosures precomputed-rands rng)))
         (pstate (cd10-prover-state pk signature header messages message-types
                                    message-disclosures precomputed-rands rng)))
    (cd10-second-challenge-of (nth 10 (octets-to-proof proof))
                              (nth 1 pstate) (nth 2 pstate) (nth 3 pstate) (nth 5 pstate)
                              (nth 6 pstate))))

;; =============================================================================================
;; 8. ProofGen (A.5.5.4) level: the witness
;; =============================================================================================

;; The values of ProofGen that the lemmas below instantiate with.
(defmacro cd10-pg-values (x)
  `(let* ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*))
          (indexes (mm-disclosure-indexes message-disclosures (len messages)))
          (disclosed-indexes (car indexes))
          (commitment-indexes (cadr indexes))
          (generators (mm-create-generators (+ (len messages) 1) *mm-api-id*))
          (pstate (cd10-prover-state pk signature header messages message-types
                                     message-disclosures precomputed-rands rng)))
     (declare (ignorable message-scalars indexes disclosed-indexes commitment-indexes
                         generators pstate))
     ,x))

;; ProofGen's proof is ProofFinalize on the prover state at the proof's challenge.
(defthm cd10-proof-gen-is-finalize-at
  (let* ((res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             precomputed-rands rng))
         (pstate (cd10-prover-state pk signature header messages message-types
                                    message-disclosures precomputed-rands rng)))
    (implies (not (mm-failp res))
             (and (not (equal (car res) :invalid))
                  (equal (car res)
                         (cd10-finalize-at pstate (nth 10 (octets-to-proof (car res))))))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use (cd7-proof-gen-is-core-proof-gen
                 (:instance cd10w-core-proof-gen-is-finalize-at
                            (generators (cd10-pg-values generators))
                            (messages (cd10-pg-values message-scalars))
                            (disclosed-indexes (cd10-pg-values disclosed-indexes))
                            (commitment-indexes (cd10-pg-values commitment-indexes)))
                 )
           :in-theory (union-theories '(cd10-prover-state cd10-finalize-at)
                                      (theory 'minimal-theory)))))

;; ProofVerifyInit as ProofVerify calls it (cd10-init-res) on ProofFinalize of the prover
;; state, at any challenge that ProofFinalize accepts, returns the state's init_res.
(defthm cd10-init-res-of-finalize-at
  (let* ((res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             precomputed-rands rng))
         (pstate (cd10-prover-state pk signature header messages message-types
                                    message-disclosures precomputed-rands rng))
         (disclosed-indexes (car (mm-disclosure-indexes message-disclosures (len messages))))
         (proof-x (cd10-finalize-at pstate cx)))
    (implies (and (not (mm-failp res))
                  (not (equal proof-x :invalid)))
             (equal (cd10-init-res pk proof-x header (mm-select messages disclosed-indexes)
                                   message-types message-disclosures)
                    (nth 0 pstate))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use (cd7-proof-gen-is-core-proof-gen
                 (:instance cd10-core-verify-init-at
                            (generators (cd10-pg-values generators))
                            (messages (cd10-pg-values message-scalars))
                            (disclosed-indexes (cd10-pg-values disclosed-indexes))
                            (commitment-indexes (cd10-pg-values commitment-indexes)))
                 (:instance mm-disclosure-indexes-bound (l (len messages)))
                 (:instance mm-disclosure-indexes-valid (l (len messages)))
                 (:instance mm-messages-to-scalars-shape (api-id *mm-api-id*))
                 (:instance mm-3-subset-scalars-are-selected-scalars
                            (m messages) (types message-types)
                            (idx (cd10-pg-values disclosed-indexes)) (api-id *mm-api-id*)))
           :in-theory (union-theories '(cd10-prover-state cd10-init-res)
                                      (theory 'minimal-theory)))))

;; ---------------------------------------------------------------------------------------------
;; The witness
;; For any second challenge C2 != c at which the rewound prover's ProofFinalize succeeds, the
;; honest proof and the rewound proof satisfy CD-10's hypotheses as a3b-transcript-pairs-p
;; uses them.
(defthm cd10-rewound-pair
  (let* ((res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             precomputed-rands rng))
         (proof (car res))
         (commitments (mm-compute-commitments (car (cadr res)) (cadr (cadr res)) *mm-api-id*))
         (disclosed-messages
          (mm-select messages (car (mm-disclosure-indexes message-disclosures (len messages)))))
         (proof2 (cd10-rewound-proof pk signature header messages message-types
                                     message-disclosures precomputed-rands rng c2)))
    (implies (and (not (mm-failp res))
                  (not (equal proof2 :invalid))
                  (not (equal c2 (nth 10 (octets-to-proof proof)))))
             (and (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (cd10-checks-and-pairing pk proof2 header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (equal (cd10-init-res pk proof header disclosed-messages message-types
                                        message-disclosures)
                         (cd10-init-res pk proof2 header disclosed-messages message-types
                                        message-disclosures))
                  (equal (nth 10 (octets-to-proof proof2)) c2)
                  (not (equal (nth 10 (octets-to-proof proof))
                              (nth 10 (octets-to-proof proof2)))))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use (cd9-b-proof-gen-verify
                 cd10-proof-gen-is-finalize-at
                 (:instance cd10-proof-verify-is-checks-and-pairing
                            (proof (car (cd7-proof-gen pk signature header ph messages
                                                       message-types message-disclosures
                                                       precomputed-rands rng)))
                            (disclosed-messages
                             (mm-select messages (car (mm-disclosure-indexes
                                                       message-disclosures (len messages)))))
                            (commitments
                             (mm-compute-commitments
                              (car (cadr (cd7-proof-gen pk signature header ph messages
                                                        message-types message-disclosures
                                                        precomputed-rands rng)))
                              (cadr (cadr (cd7-proof-gen pk signature header ph messages
                                                         message-types message-disclosures
                                                         precomputed-rands rng)))
                              *mm-api-id*)))
                 (:instance cd10-init-res-of-finalize-at
                            (cx (nth 10 (octets-to-proof
                                         (car (cd7-proof-gen pk signature header ph messages
                                                             message-types message-disclosures
                                                             precomputed-rands rng))))))
                 (:instance cd10-init-res-of-finalize-at (cx c2))
                 (:instance cd10w-finalize-parse-fields
                            (init-res (nth 0 (cd10-pg-values pstate)))
                            (cx (nth 10 (octets-to-proof
                                         (car (cd7-proof-gen pk signature header ph messages
                                                             message-types message-disclosures
                                                             precomputed-rands rng)))))
                            (e (nth 1 (cd10-pg-values pstate))) (rs (nth 2 (cd10-pg-values pstate)))
                            (um (nth 3 (cd10-pg-values pstate))) (cm (nth 4 (cd10-pg-values pstate)))
                            (cr (nth 5 (cd10-pg-values pstate))) (st (nth 6 (cd10-pg-values pstate))))
                 (:instance cd10w-finalize-parse-fields
                            (init-res (nth 0 (cd10-pg-values pstate))) (cx c2)
                            (e (nth 1 (cd10-pg-values pstate))) (rs (nth 2 (cd10-pg-values pstate)))
                            (um (nth 3 (cd10-pg-values pstate))) (cm (nth 4 (cd10-pg-values pstate)))
                            (cr (nth 5 (cd10-pg-values pstate))) (st (nth 6 (cd10-pg-values pstate))))
                 (:instance cd10w-checks-and-pairing-congruence
                            (p1 (car (cd7-proof-gen pk signature header ph messages
                                                    message-types message-disclosures
                                                    precomputed-rands rng)))
                            (p2 (cd10-rewound-proof pk signature header messages message-types
                                                    message-disclosures precomputed-rands rng
                                                    c2))
                            (dm (mm-select messages (car (mm-disclosure-indexes
                                                          message-disclosures (len messages)))))
                            (cms (mm-compute-commitments
                                  (car (cadr (cd7-proof-gen pk signature header ph messages
                                                            message-types message-disclosures
                                                            precomputed-rands rng)))
                                  (cadr (cadr (cd7-proof-gen pk signature header ph messages
                                                             message-types message-disclosures
                                                             precomputed-rands rng)))
                                  *mm-api-id*))
                            (types message-types) (disclosures message-disclosures)))
           :in-theory (union-theories '(cd10-rewound-proof cd10-finalize-at)
                                      (theory 'minimal-theory)))))

;; A second challenge exists: cd10-second-challenge is in [1, r - 1], differs from ProofGen's
;; challenge, is no bad challenge, and the rewound prover's ProofFinalize succeeds at it.
(defthm cd10-second-challenge-good
  (let* ((res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             precomputed-rands rng))
         (pstate (cd10-prover-state pk signature header messages message-types
                                    message-disclosures precomputed-rands rng))
         (c2 (cd10-second-challenge pk signature header ph messages message-types
                                    message-disclosures precomputed-rands rng)))
    (implies (not (mm-failp res))
             (and (integerp c2) (< 0 c2) (< c2 *mm-r*)
                  (not (equal c2 (nth 10 (octets-to-proof (car res)))))
                  (not (member-equal c2 (cd10-bad-challenges pstate)))
                  (not (equal (cd10-rewound-proof pk signature header messages message-types
                                                  message-disclosures precomputed-rands rng c2)
                              :invalid)))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use (cd10-proof-gen-is-finalize-at
                 (:instance cd10-second-challenge-of-good
                            (c (nth 10 (octets-to-proof
                                        (car (cd7-proof-gen pk signature header ph messages
                                                            message-types message-disclosures
                                                            precomputed-rands rng)))))
                            (init-res (nth 0 (cd10-pg-values pstate)))
                            (e (nth 1 (cd10-pg-values pstate))) (rs (nth 2 (cd10-pg-values pstate)))
                            (um (nth 3 (cd10-pg-values pstate))) (cm (nth 4 (cd10-pg-values pstate)))
                            (cr (nth 5 (cd10-pg-values pstate))) (st (nth 6 (cd10-pg-values pstate)))))
           :in-theory (union-theories '(cd10-rewound-proof cd10-finalize-at
                                        cd10-second-challenge cd10-bad-challenges)
                                      (theory 'minimal-theory)))))

;; The witness (DR-TOP non-vacuity, item 1): whenever the honest ProofGen returns a proof, it
;; and the rewound proof at the second challenge satisfy CD-10's hypotheses as
;; a3b-transcript-pairs-p states them: cd10-checks-and-pairing for both, the same
;; cd10-init-res, different challenges.
(defthm cd10-witness
  (let* ((res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             precomputed-rands rng))
         (proof (car res))
         (commitments (mm-compute-commitments (car (cadr res)) (cadr (cadr res)) *mm-api-id*))
         (disclosed-messages
          (mm-select messages (car (mm-disclosure-indexes message-disclosures (len messages)))))
         (c2 (cd10-second-challenge pk signature header ph messages message-types
                                    message-disclosures precomputed-rands rng))
         (proof2 (cd10-rewound-proof pk signature header messages message-types
                                     message-disclosures precomputed-rands rng c2)))
    (implies (not (mm-failp res))
             (and (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (cd10-checks-and-pairing pk proof2 header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (equal (cd10-init-res pk proof header disclosed-messages message-types
                                        message-disclosures)
                         (cd10-init-res pk proof2 header disclosed-messages message-types
                                        message-disclosures))
                  (not (equal (nth 10 (octets-to-proof proof))
                              (nth 10 (octets-to-proof proof2)))))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use (cd10-second-challenge-good
                 (:instance cd10-rewound-pair
                            (c2 (cd10-second-challenge pk signature header ph messages
                                                       message-types message-disclosures
                                                       precomputed-rands rng))))
           :in-theory (theory 'minimal-theory))))

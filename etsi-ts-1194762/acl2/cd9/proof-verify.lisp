; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-9 (b): completeness of the proof pseudocode of the ETSI profile "BBS with Committed
; Disclosures" (TS 119 476-2 Annex A), ProofGen (A.5.5.4) and ProofVerify (A.5.5.5) with
; CoreProofGen (A.5.6.4), CoreProofVerify (A.5.6.5), ProofInit, ProofFinalize, ProofVerifyInit and
; ProofChallengeCalculate (A.5.7.2-A.5.7.5), and PrecomputeCommitment (A.6.1.3), SHA-256 suite
; (api_id = *mm-api-id*, A.5.2.1), over the one curve model (G-1).
;
; Plain-language statement (CD-9 (b)):
;   "Whenever ProofGen(PK, signature, header, ph, messages, message_types,
;    message_disclosures, precomputed_rands) returns a proof, ProofVerify(PK, proof, header, ph,
;    select(messages, disclosed_indexes), commitments, message_types, message_disclosures)
;    returns VALID, where commitments are those ProofGen committed to (also when
;    precomputed_rands came from PrecomputeCommitment). Randomness is an input, so this holds
;    for every random choice."
;
; Theorems:
;  - cd9-b-proof-gen-verify: whenever ProofGen returns (proof, add_zkp_info), with
;    add_zkp_info = (committed_messages, commitment_rands) (A.5.5.4), the commitments
;    ProofGen committed to, compute_commitments(committed_messages, commitment_rands, api_id)
;    (A.5.6.4, A.6.1.1), are the commitments carried in the proof (octets_to_proof(proof)
;    .commitments, which A.5.5.5 lets the caller take), and ProofVerify returns VALID on PK,
;    proof, header, ph, select(messages, disclosed_indexes), those commitments, message_types
;    and message_disclosures, with disclosed_indexes the first vector of
;    disclosure_indexes(message_disclosures, L) (A.6.1.4), L = Length(messages);
;  - cd9-b-precompute-proof-gen-verify: the same when precomputed_rands is the
;    commitment_rands of PrecomputeCommitment(select(messages, commitment_indexes),
;    commitment_indexes, message_types) with commitment_indexes the second vector of
;    disclosure_indexes(message_disclosures, L) (A.6.1.3: "Precomputation and proof generation
;    MUST use the same messages, message types, original indexes"), with the commitments
;    PrecomputeCommitment returned (the proof carries exactly those).
; The first conjunct of each (the proof carries the commitments) restates CD-7's
; cd7-proof-gen-commitments and cd7-precompute-then-proof-gen, so that the statements stand
; alone; the second (VALID) is new here.
; Their only hypotheses are that the producing procedures returned a result (neither INVALID
; nor ABORT). Randomness is an input: RNG (the get_random outputs of CoreProofGen's three calls
; of calculate_random_scalars, cd7/proof-gen.lisp) and RANDOM-OCTETS (PrecomputeCommitment's)
; are universally quantified, so the theorems hold for every random choice.
;
; Models (each cites its section): cd7-proof-gen, cd7-core-proof-gen, cd7-proof-init,
; cd7-proof-finalize (cd7/proof-gen.lisp), cd7-proof-verify, cd7-core-proof-verify,
; cd7-proof-verify-init, cd7-proof-challenge-calculate (cd7/verify.lisp),
; mm-precompute-commitment, mm-compute-commitments (mm/interface.lisp), octets_to_proof
; (etsi/proof-encoding.lisp), disclosure_indexes, select (mm/messages.lisp).
;
; Also exported:
;  - cd9-core-proof-gen-verify: the same at the Core level: whenever CoreProofGen returns
;    (proof, (committed_messages, commitment_rands)) for a vector (true list) of scalar
;    messages, CoreProofVerify accepts proof with select(messages, disclosed_indexes) and
;    compute_commitments(committed_messages, commitment_rands, api_id);
;  - cd9-mm-1b-proof-verify-original-indexes: mm-1b-proof-verify-original-indexes (MM-1b) for
;    cd7-proof-verify (a functional instance, as cd7-mm-1b-proof-verify).
;
; Proof.
;  1. CoreProofVerify accepts ProofFinalize's proof of ProofInit's values
;     (cd9-core-proof-verify-of-finalize): its result is the cond of cd7-core-proof-verify-value
;     (cd7/verify.lisp); the parse of the proof is ProofFinalize's tuple (CD-5,
;     cd7-proof-finalize-parses); Recompute of that tuple is ProofInit's (T1, T2, C_tildes)
;     (g1-recompute-of-proof-init, curve/algebra.lisp), so the recomputed challenge input is
;     ProofInit's init_res and the challenge is ProofChallengeCalculate's; the pairing check
;     holds by CoreVerify's equation (cd7-pairing-ok-of-proof-init, curve/pairing.lisp); the
;     length, index and identity checks hold for the vectors CoreProofGen built; Length(header)
;     and Length(ph) are below 2^64 because calculate_domain and the challenge did not ABORT.
;  2. The values CoreProofGen passes are of the shapes step 1 needs
;     (cd9-core-proof-gen-success and the facts about calculate_random_scalars,
;     compute_commitments, ProofInit and CoreVerify below), so CoreProofVerify accepts
;     CoreProofGen's proof (cd9-core-proof-gen-verify). Openings given as an improper list are
;     read through true-list-fix: every procedure reads only their elements.
;  3. ProofVerify recomputes ProofGen's message scalars at the disclosed indexes (MM-3,
;     mm-3-subset-scalars-are-selected-scalars), its index vectors and generators, and its
;     parse checks pass on ProofFinalize's tuple; so it returns CoreProofVerify's verdict
;     (cd9-mm-1b-proof-verify-original-indexes) on CoreProofGen's arguments
;     (cd7-proof-gen-is-core-proof-gen).
;  4. With PrecomputeCommitment, the proof carries PrecomputeCommitment's commitments
;     (cd7-precompute-then-proof-gen), which are therefore the commitments of step 3.

(in-package "ETSI-CD")

(include-book "../curve/pairing")
(include-book "../cd7/proof-gen")
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; =============================================================================================
;; Facts about the pieces
;; =============================================================================================

;; ---------------------------------------------------------------------------------------------
;; CoreProofGen (A.5.6.4), ProofInit (A.5.7.2): what a successful call has checked and computed

;; The values CoreProofGen computes, named as the text names them (cd7-core-proof-gen).
(defmacro cd9-prover-values (&rest body)
  `(let* ((l (len messages))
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
          (disclosed-messages (mm-select messages disclosed-indexes))
          (undisclosed-messages (mm-select messages undisclosed-indexes))
          (random-scalars (mm-calculate-random-scalars (+ 5 u) (nth 1 rng)))
          (s-tildes (mm-calculate-random-scalars n (nth 2 rng)))
          (init-res (cd7-proof-init pk signature-result generators random-scalars header
                                    messages undisclosed-indexes commitment-indexes s-tildes
                                    api-id))
          (c (cd7-proof-challenge-calculate init-res disclosed-messages disclosed-indexes
                                            commitments commitment-indexes ph api-id))
          (proof (cd7-proof-finalize init-res c e random-scalars undisclosed-messages
                                     commitments commitment-rands s-tildes)))
     (declare (ignorable l n committed-messages commitment-rands commitments signature-result
                         e undisclosed-indexes u disclosed-messages undisclosed-messages
                         random-scalars s-tildes init-res c proof))
     ,@body))

;; A value of CoreProofGen's, with api_id = *mm-api-id*.
(defmacro cd9-pv (x)
  `(let ((api-id *mm-api-id*)) (cd9-prover-values ,x)))

(local
 (defthm cd9-core-proof-gen-success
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

;; The result of a successful CoreProofGen, as a rewrite rule (enabled where used).
(local
 (defthm cd9-core-proof-gen-is-list
   (let ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                  commitment-indexes precomputed-rands api-id rng)))
     (implies (not (mm-failp res))
              (equal res
                     (cd9-prover-values
                      (list proof (list committed-messages commitment-rands))))))
   :hints (("Goal" :use cd9-core-proof-gen-success
            :in-theory (theory 'minimal-theory)))))

(local (in-theory (disable cd9-core-proof-gen-is-list)))

;; A successful ProofInit is its body on calculate_domain's value.
(local
 (defthm cd9-proof-init-success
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
                   (equal init-res body))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable cd7-proof-init-body mm-calculate-domain
                                       mm-commitment-generators (:e mm-commitment-generators)
                                       mm-valid-generators mm-valid-indexes
                                       mm-valid-message-vector mm-slice)))))

;; A result of ProofInit's body is (A_bar, B_bar, D, T1, T2, domain, C_tildes), after the check
;; of commitment_generators.
(local
 (defthm cd9-proof-init-body-shape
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
 (defthm cd9-proof-init-body-as-list
   (let ((init-res (cd7-proof-init-body p1 q1 msg-generators domain messages
                                        undisclosed-indexes commitment-indexes a e
                                        random-scalars s-tildes commitment-gens)))
     (implies (not (mm-failp init-res))
              (equal (list (nth 0 init-res) (nth 1 init-res) (nth 2 init-res)
                           (nth 3 init-res) (nth 4 init-res) domain (nth 6 init-res))
                     init-res)))
   :rule-classes nil))

;; ---------------------------------------------------------------------------------------------
;; calculate_random_scalars (A.6.2.1): count scalars in [0, r-1]

(local
 (defthm cd9-len-of-calculate-random-scalars
   (equal (len (mm-calculate-random-scalars count random-octets))
          (nfix count))))

(local
 (defthm cd9-consp-of-calculate-random-scalars
   (equal (consp (mm-calculate-random-scalars count random-octets))
          (not (zp count)))))

(local
 (defthm cd9-valid-scalars-of-calculate-random-scalars
   (mm-valid-scalars (mm-calculate-random-scalars count random-octets))))

(local
 (defthm cd9-integer-listp-of-calculate-random-scalars
   (integer-listp (mm-calculate-random-scalars count random-octets))))

;; ---------------------------------------------------------------------------------------------
;; Openings given as an improper list (precomputed_rands is any value): the procedures read
;; only their elements, so they agree with the true list of those elements.

(local
 (defthm cd9-compute-commitments-loop-of-true-list-fix
   (equal (mm-compute-commitments-loop scalars (true-list-fix rands) y0 y1)
          (mm-compute-commitments-loop scalars rands y0 y1))))

(local
 (defthm cd9-m-responses-of-true-list-fix
   (equal (m-responses tildes (true-list-fix xs) c)
          (m-responses tildes xs c))))

(local
 (defthm cd9-finalize-tuple-of-true-list-fix
   (equal (cd7-finalize-tuple init-res challenge e-value random-scalars undisclosed-messages
                              commitments (true-list-fix commitment-rands) s-tildes)
          (cd7-finalize-tuple init-res challenge e-value random-scalars undisclosed-messages
                              commitments commitment-rands s-tildes))))

(local
 (defthm cd9-mm-valid-scalars-of-true-list-fix
   (equal (mm-valid-scalars (true-list-fix x))
          (mm-valid-scalars x))))

(local
 (defthm cd9-proof-finalize-of-true-list-fix
   (equal (cd7-proof-finalize init-res challenge e-value random-scalars undisclosed-messages
                              commitments (true-list-fix commitment-rands) s-tildes)
          (cd7-proof-finalize init-res challenge e-value random-scalars undisclosed-messages
                              commitments commitment-rands s-tildes))
   :hints (("Goal" :in-theory (disable cd7-finalize-tuple proof-to-octets)))))

(local
 (defthm cd9-integer-listp-of-true-list-fix
   (implies (mm-valid-scalars x)
            (integer-listp (true-list-fix x)))))

;; ---------------------------------------------------------------------------------------------
;; commitment_generators, compute_commitments (A.6.1.1), ProofChallengeCalculate (A.5.7.5),
;; CoreVerify (A.5.6.3), calculate_domain (A.6.2.3), select (A.2.2)

;; commitment_generators(api_id) returns two points of G1 when it succeeds.
(local
 (defthm cd9-commitment-generators-points
   (implies (not (mm-failp (mm-commitment-generators api-id)))
            (and (mm-g1p (nth 0 (mm-commitment-generators api-id)))
                 (mm-g1p (nth 1 (mm-commitment-generators api-id)))))
   :hints (("Goal" :use (:instance cd7-create-generators-valid
                                   (l 1) (api-id (append (mm-ascii "COM_DIS_") api-id)))
            :in-theory (e/d (mm-valid-generators) (mm-create-generators (:e mm-ascii)))))))

(local
 (defthm cd9-compute-commitments-success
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

(local
 (defthm cd9-challenge-success
   (let ((c (cd7-proof-challenge-calculate init-res disclosed-messages disclosed-indexes
                                           commitments commitment-indexes ph api-id)))
     (implies (not (mm-failp c))
              (and (<= (len ph) *u64-max*)
                   (equal c (mm-hash-to-scalar
                             (proof-challenge-octets init-res disclosed-messages
                                                     disclosed-indexes commitments
                                                     commitment-indexes ph)
                             (cd7-proof-dst api-id))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable proof-challenge-octets mm-hash-to-scalar
                                       cd7-proof-dst)))))

;; CoreVerify returned VALID: its decoders succeeded and its pairing equation holds.
(local
 (defthm cd9-core-verify-valid
   (let* ((signature-result (mm-octets-to-signature signature))
          (a (car signature-result))
          (e (cadr signature-result))
          (w (mm-octets-to-pubkey pk))
          (l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (mm-dot msg-generators messages))))
     (implies (equal (mm-core-verify pk signature generators header messages api-id) :valid)
              (and (not (equal signature-result :invalid))
                   (mm-g1p a)
                   (natp e)
                   (not (equal w :invalid))
                   (mm-g2p w)
                   (equal (mm-gt-mul (mm-pairing a w)
                                     (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                          (mm-gt-identity)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-octets-to-signature mm-octets-to-pubkey mm-decode-g1
                                    curve-g1-subgroup-check curve-g2-subgroup-check
                                    curve-g1p-not-invalid curve-g2p-not-invalid)
                                   (mm-1-octets-to-signature-extra-rejections
                                    mm-1-octets-to-pubkey-extra-rejections
                                    mm-1-core-verify-extra-rejections
                                    mm-calculate-domain g1-mm-dot-is-dot mm-dot mm-slice-1
                                    g1-lc-meta-correct))))))

;; calculate_domain ABORTs when Length(header) > 2^64 - 1.
(local
 (defthm cd9-calculate-domain-long-header
   (implies (> (len header) *u64-max*)
            (equal (mm-calculate-domain pk q1 h-points header api-id) :abort))
   :hints (("Goal" :in-theory (enable mm-calculate-domain)))))

;; The disclosed messages of a valid message vector at valid indexes are a valid message
;; vector (A.6.1.4).
(local
 (defthm cd9-valid-scalars-of-select
   (implies (and (mm-valid-scalars m)
                 (m-index-listp i (len m)))
            (mm-valid-scalars (mm-select m i)))
   :hints (("Goal" :in-theory (enable mm-select)))))

(local
 (defthm cd9-valid-message-vector-of-select
   (implies (and (mm-valid-message-vector m)
                 (mm-valid-indexes i (len m)))
            (mm-valid-message-vector (mm-select m i)))
   :hints (("Goal" :in-theory (enable mm-valid-message-vector)
            :use (:instance mm-valid-indexes-len (idx i) (l (len m)))))))

;; =============================================================================================
;; 1. CoreProofVerify accepts ProofFinalize's proof of ProofInit's values
;; =============================================================================================

;; The values of cd9-core-proof-verify-of-finalize, for its hints.
(defmacro cd9-v (x)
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
          (c (mm-hash-to-scalar (proof-challenge-octets init-res
                                                        (mm-select messages disclosed-indexes)
                                                        disclosed-indexes commitments
                                                        commitment-indexes ph)
                                (cd7-proof-dst *mm-api-id*)))
          (proof (cd7-proof-finalize init-res c e random-scalars
                                     (mm-select messages undisclosed-indexes)
                                     commitments commitment-rands s-tildes))
          (w (mm-octets-to-pubkey pk)))
     (declare (ignorable l q1 msg-generators domain cg undisclosed-indexes init-res
                         commitments c proof w))
     ,x))

;; CoreProofVerify (A.5.6.5) accepts ProofFinalize's proof (A.5.7.3) of ProofInit's values
;; (A.5.7.2) when the challenge is ProofChallengeCalculate's (A.5.7.5) on them, the signature
;; (A, e) satisfies CoreVerify's equation, and the inputs pass CoreProofGen's validation.
(local
 (defthm cd9-core-proof-verify-of-finalize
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
          (c (mm-hash-to-scalar (proof-challenge-octets init-res
                                                        (mm-select messages disclosed-indexes)
                                                        disclosed-indexes commitments
                                                        commitment-indexes ph)
                                (cd7-proof-dst *mm-api-id*)))
          (proof (cd7-proof-finalize init-res c e random-scalars
                                     (mm-select messages undisclosed-indexes)
                                     commitments commitment-rands s-tildes))
          (w (mm-octets-to-pubkey pk))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (mm-dot msg-generators messages))))
     (implies (and (not (equal proof :invalid))
                   (not (mm-failp init-res))
                   (not (mm-failp domain))
                   (not (mm-failp commitments))
                   (<= (len ph) *u64-max*)
                   ;; the signature: CoreVerify's decoders and equation
                   (mm-g1p a) (integerp e)
                   (not (equal w :invalid)) (mm-g2p w)
                   (equal (mm-gt-mul (mm-pairing a w)
                                     (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                          (mm-gt-identity))
                   ;; the inputs CoreProofGen validated
                   (true-listp messages)
                   (mm-valid-message-vector messages)
                   (mm-valid-generators generators l)
                   (mm-valid-indexes disclosed-indexes l)
                   (mm-valid-indexes commitment-indexes l)
                   (mm-disjoint disclosed-indexes commitment-indexes)
                   ;; the random scalars and openings
                   (integer-listp random-scalars)
                   (equal (len random-scalars) (+ 5 (len undisclosed-indexes)))
                   (not (equal (mod (nth 1 random-scalars) *mm-r*) 0))
                   (integer-listp s-tildes)
                   (equal (len s-tildes) (len commitment-indexes))
                   (integer-listp commitment-rands)
                   (equal (len commitment-rands) (len commitment-indexes)))
              (equal (cd7-core-proof-verify pk proof generators header ph
                                            (mm-select messages disclosed-indexes)
                                            disclosed-indexes commitment-indexes commitments
                                            *mm-api-id*)
                     :valid)))
   :rule-classes nil
   :hints (("Goal"
            :do-not-induct t
            :use ((:instance cd7-core-proof-verify-value
                             (l (len messages))
                             (disclosed-messages (mm-select messages disclosed-indexes))
                             (commitments (cd9-v commitments))
                             (proof (cd9-v proof)))
                  (:instance g1-recompute-of-proof-init
                             (p1 (mm-g1-p1)) (q1 (cd9-v q1))
                             (msg-generators (cd9-v msg-generators))
                             (domain (cd9-v domain)) (l (len messages))
                             (commitment-gens (cd9-v cg)) (c (cd9-v c)))
                  (:instance cd7-pairing-ok-of-proof-init
                             (p1 (mm-g1-p1)) (q1 (cd9-v q1))
                             (msg-generators (cd9-v msg-generators))
                             (domain (cd9-v domain))
                             (undisclosed-indexes (cd9-v undisclosed-indexes))
                             (commitment-gens (cd9-v cg)) (w (cd9-v w)))
                  (:instance cd9-proof-init-body-shape
                             (p1 (mm-g1-p1)) (q1 (cd9-v q1))
                             (msg-generators (cd9-v msg-generators))
                             (domain (cd9-v domain))
                             (undisclosed-indexes (cd9-v undisclosed-indexes))
                             (commitment-gens (cd9-v cg)))
                  (:instance cd9-proof-init-body-as-list
                             (p1 (mm-g1-p1)) (q1 (cd9-v q1))
                             (msg-generators (cd9-v msg-generators))
                             (domain (cd9-v domain))
                             (undisclosed-indexes (cd9-v undisclosed-indexes))
                             (commitment-gens (cd9-v cg)))
                  (:instance cd9-commitment-generators-points (api-id *mm-api-id*)))
            :in-theory (disable cd7-core-proof-verify cd7-recompute cd7-proof-init-body
                                proof-challenge-octets mm-hash-to-scalar mm-calculate-domain
                                mm-commitment-generators (:e mm-commitment-generators)
                                octets-to-proof mm-octets-to-pubkey mm-complement mm-select
                                mm-compute-commitments-loop cd7-proof-finalize
                                g1-lc-meta-correct g1-algebra-rules cd7-pairing-ok
                                mm-1-octets-to-pubkey-extra-rejections
                                mm-core-sign-a mm-core-sign-b mm-core-sign-e
                                mm-core-sign-domain mm-add-dot-is-bbs12-sum)))))

;; The procedures stay closed in the steps below.
(local
 (deftheory cd9-b-closed
   '(cd7-core-proof-gen cd7-proof-init cd7-proof-init-body cd7-proof-challenge-calculate
     cd7-proof-finalize cd7-core-proof-verify cd7-recompute proof-challenge-octets
     mm-hash-to-scalar mm-calculate-domain mm-commitment-generators
     (:e mm-commitment-generators) octets-to-proof mm-octets-to-pubkey mm-octets-to-signature
     mm-complement mm-select mm-compute-commitments mm-compute-commitments-loop
     mm-calculate-random-scalars mm-core-verify mm-valid-generators mm-valid-indexes
     mm-valid-message-vector mm-disjoint g1-lc-meta-correct cd7-pairing-ok
     mm-1-octets-to-pubkey-extra-rejections mm-1-octets-to-signature-extra-rejections
     mm-1-core-verify-extra-rejections mm-core-sign-a mm-core-sign-b mm-core-sign-e
     mm-core-sign-domain mm-add-dot-is-bbs12-sum)))

;; The same with ProofInit's result, the commitments and the challenge as named values (so
;; that the next step can name them by CoreProofGen's terms), and the openings any vector of
;; scalars.
(local
 (defthm cd9-core-proof-verify-of-values
   (let* ((l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
          (cg (mm-commitment-generators *mm-api-id*))
          (undisclosed-indexes (mm-complement disclosed-indexes l))
          (w (mm-octets-to-pubkey pk))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (mm-dot msg-generators messages))))
     (implies (and (equal init-res
                          (cd7-proof-init-body (mm-g1-p1) q1 msg-generators domain messages
                                               undisclosed-indexes commitment-indexes a e
                                               random-scalars s-tildes cg))
                   (not (mm-failp init-res))
                   (equal commitments
                          (mm-compute-commitments-loop (mm-select messages commitment-indexes)
                                                       commitment-rands (nth 0 cg) (nth 1 cg)))
                   (not (mm-failp commitments))
                   (equal c (mm-hash-to-scalar
                             (proof-challenge-octets init-res
                                                     (mm-select messages disclosed-indexes)
                                                     disclosed-indexes commitments
                                                     commitment-indexes ph)
                             (cd7-proof-dst *mm-api-id*)))
                   (not (equal (cd7-proof-finalize init-res c e random-scalars
                                                   (mm-select messages undisclosed-indexes)
                                                   commitments commitment-rands s-tildes)
                               :invalid))
                   (not (mm-failp domain))
                   (<= (len ph) *u64-max*)
                   (mm-g1p a) (integerp e)
                   (not (equal w :invalid)) (mm-g2p w)
                   (equal (mm-gt-mul (mm-pairing a w)
                                     (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                          (mm-gt-identity))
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
                   (equal (len commitment-rands) (len commitment-indexes)))
              (equal (cd7-core-proof-verify pk
                                            (cd7-proof-finalize
                                             init-res c e random-scalars
                                             (mm-select messages undisclosed-indexes)
                                             commitments commitment-rands s-tildes)
                                            generators header ph
                                            (mm-select messages disclosed-indexes)
                                            disclosed-indexes commitment-indexes commitments
                                            *mm-api-id*)
                     :valid)))
   :rule-classes nil
   :hints (("Goal" :do-not-induct t
            :use ((:instance cd9-core-proof-verify-of-finalize
                             (commitment-rands (true-list-fix commitment-rands))))
            :in-theory (set-difference-theories (current-theory :here)
                                                (theory 'cd9-b-closed))))))

;; =============================================================================================
;; 2. CoreProofGen-level completeness
;; =============================================================================================

;; Whenever CoreProofGen (A.5.6.4) returns (proof, (committed_messages, commitment_rands)) for a
;; vector (true list) of scalar messages, CoreProofVerify (A.5.6.5) accepts proof with the
;; disclosed scalars select(messages, disclosed_indexes) and the commitments
;; compute_commitments(committed_messages, commitment_rands, api_id).
(defthm cd9-core-proof-gen-verify
  (let* ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                  commitment-indexes precomputed-rands *mm-api-id* rng))
         (commitments (mm-compute-commitments (car (cadr res)) (cadr (cadr res)) *mm-api-id*)))
    (implies (and (not (mm-failp res))
                  (true-listp messages))
             (equal (cd7-core-proof-verify pk (car res) generators header ph
                                           (mm-select messages disclosed-indexes)
                                           disclosed-indexes commitment-indexes commitments
                                           *mm-api-id*)
                    :valid)))
  :rule-classes nil
  :hints (("Goal"
           :do-not-induct t
           :use ((:instance cd9-core-proof-gen-success (api-id *mm-api-id*))
                 (:instance cd9-proof-init-success
                            (signature (cd9-pv signature-result))
                            (random-scalars (cd9-pv random-scalars))
                            (undisclosed-indexes (cd9-pv undisclosed-indexes))
                            (s-tildes (cd9-pv s-tildes))
                            (api-id *mm-api-id*))
                 (:instance cd9-compute-commitments-success
                            (committed-scalars (cd9-pv committed-messages))
                            (commitment-rands (cd9-pv commitment-rands))
                            (api-id *mm-api-id*))
                 (:instance cd9-core-verify-valid (api-id *mm-api-id*))
                 (:instance cd9-challenge-success
                            (init-res (cd9-pv init-res))
                            (disclosed-messages (cd9-pv disclosed-messages))
                            (commitments (cd9-pv commitments))
                            (api-id *mm-api-id*))
                 (:instance cd9-core-proof-verify-of-values
                            (a (nth 0 (cd9-pv signature-result)))
                            (e (cd9-pv e))
                            (random-scalars (cd9-pv random-scalars))
                            (s-tildes (cd9-pv s-tildes))
                            (commitment-rands (cd9-pv commitment-rands))
                            (init-res (cd9-pv init-res))
                            (commitments (cd9-pv commitments))
                            (c (cd9-pv c))))
           :in-theory (union-theories '(cd9-core-proof-gen-is-list)
                                      (set-difference-theories (current-theory :here)
                                                               (theory 'cd9-b-closed))))))

;; =============================================================================================
;; 3. The interface: ProofGen (A.5.5.4) and ProofVerify (A.5.5.5)
;; =============================================================================================

;; MM-1b at the original indexes (mm-1b-proof-verify-original-indexes, mm/interface.lisp) for
;; cd7-proof-verify: if the disclosed messages are those of a message vector m that maps under
;; message_types, ProofVerify's verdict is CoreProofVerify's on the scalars of m at the
;; disclosed indexes, after ProofVerify's parse checks. A functional instance, as
;; cd7-mm-1b-proof-verify (cd7/proof-gen.lisp).
(defthm cd9-mm-1b-proof-verify-original-indexes
  (let* ((l (len m))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (proof-result (octets-to-proof proof))
         (generators (mm-create-generators (+ l 1) *mm-api-id*)))
    (implies (and (equal (len message-disclosures) l)
                  (not (mm-failp (mm-messages-to-scalars m message-types *mm-api-id*)))
                  (not (eq indexes :invalid)))
             (equal (cd7-proof-verify pk proof header ph (mm-select m disclosed-indexes)
                                      commitments message-types message-disclosures)
                    (cond ((not (equal (len commitments) (len commitment-indexes))) :invalid)
                          ((eq proof-result :invalid) :invalid)
                          ((or (not (equal (len (nth 6 proof-result))
                                           (- l (len disclosed-indexes))))
                               (not (equal (nth 7 proof-result) (len commitment-indexes))))
                           :invalid)
                          ((not (equal (nth 8 proof-result) commitments)) :invalid)
                          ((mm-failp generators) generators)
                          (t (cd7-core-proof-verify
                              pk proof generators header ph
                              (mm-select (mm-messages-to-scalars m message-types *mm-api-id*)
                                         disclosed-indexes)
                              disclosed-indexes commitment-indexes commitments
                              *mm-api-id*))))))
  :rule-classes nil
  :hints (("Goal" :use ((:functional-instance mm-1b-proof-verify-original-indexes
                         (mm-proof-verify cd7-proof-verify)
                         (mm-core-proof-verify cd7-core-proof-verify)
                         (mm-octets-to-proof octets-to-proof)
                         (mm-proof-result-m-hats (lambda (pr) (nth 6 pr)))
                         (mm-proof-result-n (lambda (pr) (nth 7 pr)))
                         (mm-proof-result-commitments (lambda (pr) (nth 8 pr)))))
           :in-theory (disable cd7-core-proof-verify octets-to-proof mm-messages-to-scalars
                               mm-create-generators mm-disclosure-indexes))))

;; ProofVerify on a result RES of CoreProofGen on ProofGen's arguments (messages_to_scalars,
;; the index vectors of disclosure_indexes, create_generators(L + 1, api_id); A.5.5.4).
(local
 (defthm cd9-proof-verify-of-core-result
   (let* ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*))
          (indexes (mm-disclosure-indexes message-disclosures (len messages)))
          (disclosed-indexes (car indexes))
          (commitment-indexes (cadr indexes))
          (generators (mm-create-generators (+ (len messages) 1) *mm-api-id*))
          (commitments (mm-compute-commitments (car (cadr res)) (cadr (cadr res))
                                               *mm-api-id*)))
     (implies (and (equal res (cd7-core-proof-gen pk signature generators header ph
                                                  message-scalars disclosed-indexes
                                                  commitment-indexes precomputed-rands
                                                  *mm-api-id* rng))
                   (not (mm-failp res))
                   (not (mm-failp message-scalars))
                   (not (equal indexes :invalid))
                   (not (mm-failp generators)))
              (and (equal (nth 8 (octets-to-proof (car res))) commitments)
                   (equal (cd7-proof-verify pk (car res) header ph
                                            (mm-select messages disclosed-indexes)
                                            commitments message-types message-disclosures)
                          :valid))))
   :rule-classes nil
   :hints (("Goal"
            :do-not-induct t
            :use ((:instance cd9-mm-1b-proof-verify-original-indexes
                             (m messages)
                             (proof (car res))
                             (commitments (mm-compute-commitments (car (cadr res))
                                                                  (cadr (cadr res))
                                                                  *mm-api-id*)))
                  (:instance cd9-core-proof-gen-verify
                             (generators (mm-create-generators (+ (len messages) 1)
                                                               *mm-api-id*))
                             (messages (mm-messages-to-scalars messages message-types
                                                               *mm-api-id*))
                             (disclosed-indexes (car (mm-disclosure-indexes
                                                      message-disclosures (len messages))))
                             (commitment-indexes (cadr (mm-disclosure-indexes
                                                        message-disclosures (len messages)))))
                  (:instance cd9-core-proof-gen-success
                             (generators (mm-create-generators (+ (len messages) 1)
                                                               *mm-api-id*))
                             (messages (mm-messages-to-scalars messages message-types
                                                               *mm-api-id*))
                             (disclosed-indexes (car (mm-disclosure-indexes
                                                      message-disclosures (len messages))))
                             (commitment-indexes (cadr (mm-disclosure-indexes
                                                        message-disclosures (len messages))))
                             (api-id *mm-api-id*))
                  (:instance mm-disclosure-indexes-bound (l (len messages)))
                  (:instance mm-disclosure-indexes-valid (l (len messages)))
                  (:instance mm-messages-to-scalars-shape (api-id *mm-api-id*)))
            :in-theory (union-theories '(cd9-core-proof-gen-is-list mm-valid-indexes)
                                       (set-difference-theories
                                        (current-theory :here)
                                        (union-theories (theory 'cd9-b-closed)
                                                        '(mm-messages-to-scalars
                                                          cd7-proof-verify
                                                          cd5-decode-count
                                                          mm-valid-message-types
                                                          mm-disclosure-indexes
                                                          mm-create-generators
                                                          (:e mm-create-generators)
                                                          mm-disclosure-indexes-valid
                                                          mm-messages-to-scalars-shape))))))))

;; CD-9 (b). Whenever ProofGen returns (proof, (committed_messages, commitment_rands)), the
;; proof carries the commitments compute_commitments(committed_messages, commitment_rands,
;; api_id), and ProofVerify accepts the proof with them and the messages at the disclosed
;; indexes.
(defthm cd9-b-proof-gen-verify
  (let* ((res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             precomputed-rands rng))
         (proof (car res))
         (committed-messages (car (cadr res)))
         (commitment-rands (cadr (cadr res)))
         (commitments (mm-compute-commitments committed-messages commitment-rands *mm-api-id*))
         (disclosed-indexes (car (mm-disclosure-indexes message-disclosures (len messages)))))
    (implies (not (mm-failp res))
             (and (equal (nth 8 (octets-to-proof proof)) commitments)
                  (equal (cd7-proof-verify pk proof header ph
                                           (mm-select messages disclosed-indexes)
                                           commitments message-types message-disclosures)
                         :valid))))
  :hints (("Goal"
           :use (cd7-proof-gen-is-core-proof-gen
                 (:instance cd9-proof-verify-of-core-result
                            (res (cd7-proof-gen pk signature header ph messages message-types
                                                message-disclosures precomputed-rands rng))))
           :in-theory (theory 'minimal-theory))))

;; =============================================================================================
;; 4. With PrecomputeCommitment (A.6.1.3)
;; =============================================================================================

;; Equal commitments give the same verdict.
(local
 (defthm cd9-proof-verify-of-equal-commitments
   (implies (and (equal z x)
                 (equal z y)
                 (equal (cd7-proof-verify pk proof header ph disclosed-messages x message-types
                                          message-disclosures)
                        :valid))
            (equal (cd7-proof-verify pk proof header ph disclosed-messages y message-types
                                     message-disclosures)
                   :valid))
   :rule-classes nil))

;; The arguments of the theorem below, for its hint.
(defmacro cd9-pre (x)
  `(let* ((indexes (mm-disclosure-indexes message-disclosures (len messages)))
          (disclosed-indexes (car indexes))
          (commitment-indexes (cadr indexes))
          (pre (mm-precompute-commitment (mm-select messages commitment-indexes)
                                         commitment-indexes message-types random-octets))
          (res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                              (cadr pre) rng)))
     (declare (ignorable indexes disclosed-indexes commitment-indexes pre res))
     ,x))

;; CD-9 (b) with PrecomputeCommitment. If PrecomputeCommitment(select(messages,
;; commitment_indexes), commitment_indexes, message_types) returns (commitments,
;; commitment_rands) and ProofGen with precomputed_rands = commitment_rands returns a proof,
;; the proof carries those commitments and ProofVerify accepts it with them.
(defthm cd9-b-precompute-proof-gen-verify
  (let* ((indexes (mm-disclosure-indexes message-disclosures (len messages)))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (pre (mm-precompute-commitment (mm-select messages commitment-indexes)
                                        commitment-indexes message-types random-octets))
         (commitments (car pre))
         (commitment-rands (cadr pre))
         (res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             commitment-rands rng)))
    (implies (and (not (mm-failp pre))
                  (not (mm-failp res)))
             (and (equal (nth 8 (octets-to-proof (car res))) commitments)
                  (equal (cd7-proof-verify pk (car res) header ph
                                           (mm-select messages disclosed-indexes)
                                           commitments message-types message-disclosures)
                         :valid))))
  :hints (("Goal"
           :use (cd7-precompute-then-proof-gen
                 (:instance cd9-b-proof-gen-verify
                            (precomputed-rands (cd9-pre (cadr pre))))
                 (:instance cd9-proof-verify-of-equal-commitments
                            (proof (cd9-pre (car res)))
                            (disclosed-messages (cd9-pre (mm-select messages disclosed-indexes)))
                            (z (cd9-pre (nth 8 (octets-to-proof (car res)))))
                            (x (cd9-pre (mm-compute-commitments (car (cadr res))
                                                                (cadr (cadr res))
                                                                *mm-api-id*)))
                            (y (cd9-pre (car pre)))))
           :in-theory (theory 'minimal-theory))))

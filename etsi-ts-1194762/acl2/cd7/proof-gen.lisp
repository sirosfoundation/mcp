; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-7 (c): the prover's pseudocode of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A), ProofGen (A.5.5.4), CoreProofGen (A.5.6.4), ProofInit (A.5.7.2),
; ProofFinalize (A.5.7.3), and its relation to PrecomputeCommitment (A.6.1.3), SHA-256 suite
; (api_id = *mm-api-id*).
;
; Theorems:
;  - cd7-proof-gen-commitments: whenever ProofGen returns (proof, (committed_messages,
;    commitment_rands)), committed_messages = select(messages_to_scalars(messages,
;    message_types), commitment_indexes), commitment_rands = precomputed_rands when given, and
;    the commitments of octets_to_proof(proof) are compute_commitments(committed_messages,
;    commitment_rands, api_id) (A.6.1.1, mm/interface.lisp);
;  - cd7-precompute-then-proof-gen: PrecomputeCommitment (mm/interface.lisp) and ProofGen
;    compute the same commitments: if PrecomputeCommitment(select(messages, C), C,
;    message_types) returns (commitments, commitment_rands) and ProofGen, given the same
;    messages and message_types, a message_disclosures whose COMMIT positions are C, and
;    precomputed_rands = commitment_rands, returns a proof, then that proof carries
;    exactly those commitments (and returns those openings in add_zkp_info);
;  - cd7-core-proof-gen-shape: whenever CoreProofGen returns a proof, its parse
;    (octets_to_proof) has the shape of an honest transcript: (A_bar, B_bar, D) of ProofInit,
;    e_hat = e~ + e c, r1_hat = r1~ - r1 c, r3_hat = r3~ - r2^(-1) c,
;    m_hats[k] = m~_k + messages[u_k] c, N, the commitments, s_hats[b] = s~_b + s_b c, and the
;    challenge c of ProofChallengeCalculate on ProofInit's (A_bar, B_bar, D, T1, T2, domain,
;    C_tildes), all mod r, with the masks and witnesses named by their source (the
;    randomness RNG, the signature, the messages, the openings); and the side facts:
;    CoreVerify returned VALID, r1 != 0, r2 != 0, and the parse is a valid proof tuple (A_bar,
;    B_bar, D and the commitments are not the identity);
;  - cd7-proof-gen-is-core-proof-gen: a result of ProofGen is CoreProofGen's on the mapped
;    scalars, the generators and the index vectors, so the CoreProofGen theorems apply;
;  - cd7-mm-1b-proof-verify, cd7-mm-1b-proof-gen: cd7-proof-verify and cd7-proof-gen are
;    mm-proof-verify and mm-proof-gen (MM-1b) with these Core operations (functional
;    instances of mm-1b-proof-verify and mm-1b-proof-gen).
;
; The computation of ProofInit after its input validation and of ProofFinalize's responses
; (cd7-proof-init-body, cd7-finalize-tuple) is the instance of the macro cd7-def-prover
; (prover.lisp) over the curve model's G1.
;
; Randomness is an input: RNG = (list O1 O2 O3), the get_random outputs of the three calls
; of calculate_random_scalars in CoreProofGen (commitment_rands when precomputed_rands is
; NONE, random_scalars, s_tildes). NONE is the keyword :NONE.
;
; Carrier. Every point here is a point of the one G1 of the curve model (curve/model.lisp, G-1):
; A, A_bar, B_bar, D, T1, T2, C_tildes and the commitments. The in_g1 checks of proof_to_octets
; (CD-5) and of the challenge input (CD-6) follow from closure (in-g1-is-mm, verify.lisp).

(in-package "ETSI-CD")

(include-book "verify")
(include-book "prover")
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/len" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; ProofInit (A.5.7.2)

;; A.5.7.2 ProofInit(PK, signature, generators, random_scalars, header, messages,
;; undisclosed_indexes, commitment_indexes, s_tildes, api_id). SIGNATURE is (list A e). The
;; input validation, calculate_domain and commitment_generators are here; the rest of the
;; procedure is cd7-proof-init-body (prover.lisp: B, D, A_bar, B_bar, their identity check, T1,
;; T2, the check of commitment_generators' result, C_tildes). The text unpacks random_scalars
;; before its r1 == 0 OR r2 == 0 check; the body unpacks it again.
(defun cd7-proof-init (pk signature generators random-scalars header messages
                          undisclosed-indexes commitment-indexes s-tildes api-id)
  (let ((a (nth 0 signature))
        (e (nth 1 signature)))
    (if (or (equal a (mm-g1-identity))
            (not (integerp e)) (<= e 0) (>= e *mm-r*))
        :invalid
      (let ((l (len messages))
            (u (len undisclosed-indexes))
            (n (len commitment-indexes)))
        (cond ((or (not (mm-valid-message-vector messages))
                   (not (mm-valid-generators generators l)))
               :invalid)
              ((not (mm-valid-indexes undisclosed-indexes l))
               ;; INVALID, as in BBS-15.
               :invalid)
              ((or (not (mm-valid-indexes commitment-indexes l))
                   (not (subsetp-equal commitment-indexes undisclosed-indexes)))
               :invalid)
              ((or (not (equal (len random-scalars) (+ u 5)))
                   (not (equal (len s-tildes) n))
                   (not (mm-valid-scalars random-scalars))
                   (not (mm-valid-scalars s-tildes)))
               :invalid)
              ((or (equal (nth 0 random-scalars) 0) (equal (nth 1 random-scalars) 0))
               ;; IF r1 == 0 OR r2 == 0 RETURN INVALID
               :invalid)
              (t
               (let* ((q1 (nth 0 generators))
                      (msg-generators (mm-slice generators 1 l))
                      (domain (mm-calculate-domain pk q1 msg-generators header api-id)))
                 ;; The text does not check calculate_domain's result: its ABORT
                 ;; (Length(header) > 2^64 - 1) propagates; its INVALID cannot occur after
                 ;; valid_generators (mm-calculate-domain-valid) and is returned as such.
                 (if (mm-failp domain)
                     domain
                   ;; commitment_generators(api_id) is passed as a value; the body checks it
                   ;; where the text does (after the identity check).
                   (cd7-proof-init-body (mm-g1-p1) q1 msg-generators domain messages
                                        undisclosed-indexes commitment-indexes a e
                                        random-scalars s-tildes
                                        (mm-commitment-generators api-id))))))))))

;; ---------------------------------------------------------------------------------------------
;; ProofFinalize (A.5.7.3)

;; A.5.7.3 ProofFinalize(init_res, challenge, e_value, random_scalars, undisclosed_messages,
;; commitments, commitment_rands, s_tildes). The input validation is here; the responses and
;; the proof tuple are cd7-finalize-tuple (prover.lisp), whose response loops are cd7-responses.
(defun cd7-proof-finalize (init-res challenge e-value random-scalars undisclosed-messages
                                    commitments commitment-rands s-tildes)
  (let ((c-tildes (nth 6 init-res))
        (u (len undisclosed-messages))
        (n (len commitments)))
    (cond ((or (> n u) (not (mm-valid-message-vector undisclosed-messages))) :invalid)
          ((or (not (equal (len random-scalars) (+ u 5)))
               (not (equal (len commitment-rands) n))
               (not (equal (len s-tildes) n))
               (not (equal (len c-tildes) n)))
           :invalid)
          ((or (not (mm-valid-scalars random-scalars))
               (not (mm-valid-scalars commitment-rands))
               (not (mm-valid-scalars s-tildes)))
           :invalid)
          ((or (not (integerp challenge)) (<= challenge 0) (>= challenge *mm-r*)
               (not (integerp e-value)) (<= e-value 0) (>= e-value *mm-r*))
           :invalid)
          ((or (equal (nth 0 random-scalars) 0) (equal (nth 1 random-scalars) 0))
           :invalid)
          (t (proof-to-octets (cd7-finalize-tuple init-res challenge e-value random-scalars
                                                  undisclosed-messages commitments
                                                  commitment-rands s-tildes))))))

;; ---------------------------------------------------------------------------------------------
;; CoreProofGen (A.5.6.4) and ProofGen (A.5.5.4)

;; A.5.6.4 CoreProofGen(PK, signature, generators, header, ph, messages, disclosed_indexes,
;; commitment_indexes, precomputed_rands, api_id). Returns (list proof (list
;; committed_messages commitment_rands)), :INVALID or :ABORT.
(defun cd7-core-proof-gen (pk signature generators header ph messages disclosed-indexes
                              commitment-indexes precomputed-rands api-id rng)
  (let ((l (len messages)))
    (cond ((or (not (mm-valid-message-vector messages))
               (not (mm-valid-generators generators l)))
           :invalid)
          ((or (not (mm-valid-indexes disclosed-indexes l))
               (not (mm-valid-indexes commitment-indexes l))
               (not (mm-disjoint disclosed-indexes commitment-indexes)))
           :invalid)
          (t
           ;; "IF CoreVerify(...) != VALID RETURN INVALID". CoreVerify ABORTs when
           ;; calculate_domain does (Length(header) > 2^64 - 1); the model propagates that ABORT
           ;; (A.2.1: "a caller of an aborting subroutine also aborts") instead of returning
           ;; INVALID as the line literally says. Either is a failure; no theorem depends on
           ;; which.
           (let ((verified (mm-core-verify pk signature generators header messages api-id)))
             (cond
              ((eq verified :abort) :abort)
              ((not (equal verified :valid)) :invalid)
              (t
               ;; // Commitments
               (let* ((n (len commitment-indexes))
                      (committed-messages (mm-select messages commitment-indexes))
                      (commitment-rands (if (eq precomputed-rands :none)
                                            (mm-calculate-random-scalars n (nth 0 rng))
                                          precomputed-rands))
                      (commitments (mm-compute-commitments committed-messages
                                                           commitment-rands api-id)))
                 (if (mm-failp commitments)
                     commitments
                   ;; // Proof Generation
                   (let ((signature-result (mm-octets-to-signature signature)))
                     (if (eq signature-result :invalid)
                         :invalid
                       (let* ((e (nth 1 signature-result))
                              (undisclosed-indexes (mm-complement disclosed-indexes l))
                              (u (len undisclosed-indexes))
                              (disclosed-messages (mm-select messages disclosed-indexes))
                              (undisclosed-messages (mm-select messages undisclosed-indexes))
                              (random-scalars (mm-calculate-random-scalars (+ 5 u) (nth 1 rng)))
                              (s-tildes (mm-calculate-random-scalars n (nth 2 rng))))
                         (if (or (equal (nth 0 random-scalars) 0)
                                 (equal (nth 1 random-scalars) 0))
                             :invalid
                           (let ((init-res (cd7-proof-init pk signature-result generators
                                                           random-scalars header messages
                                                           undisclosed-indexes
                                                           commitment-indexes s-tildes
                                                           api-id)))
                             (if (mm-failp init-res)
                                 init-res
                               (let ((c (cd7-proof-challenge-calculate
                                         init-res disclosed-messages disclosed-indexes
                                         commitments commitment-indexes ph api-id)))
                                 (cond ((eq c :abort) :abort)
                                       ((or (eq c :invalid) (equal c 0)) :invalid)
                                       (t
                                        (let ((proof (cd7-proof-finalize
                                                      init-res c e random-scalars
                                                      undisclosed-messages commitments
                                                      commitment-rands s-tildes)))
                                          (if (eq proof :invalid)
                                              :invalid
                                            (list proof
                                                  (list committed-messages
                                                        commitment-rands))))))))))))))))))))))

;; A.5.5.4 ProofGen(PK, signature, header, ph, messages, message_types, message_disclosures,
;; precomputed_rands), with the profile's api_id. As mm-proof-gen (mm/interface.lisp) with
;; the CoreProofGen above.
(defun cd7-proof-gen (pk signature header ph messages message-types message-disclosures
                         precomputed-rands rng)
  (let ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*)))
    (if (mm-failp message-scalars)
        message-scalars
      (let* ((l (len message-scalars))
             (indexes (mm-disclosure-indexes message-disclosures l)))
        (if (eq indexes :invalid)
            :invalid
          (let ((disclosed-indexes (car indexes))
                (commitment-indexes (cadr indexes))
                (generators (mm-create-generators (+ l 1) *mm-api-id*)))
            (if (mm-failp generators)
                generators
              (cd7-core-proof-gen pk signature generators header ph message-scalars
                                  disclosed-indexes commitment-indexes precomputed-rands
                                  *mm-api-id* rng))))))))

;; ---------------------------------------------------------------------------------------------
;; CD-7 (c): the commitments of ProofGen and PrecomputeCommitment

(defthm cd7-proof-to-octets-valid
  (implies (not (equal (proof-to-octets p) :invalid))
           (valid-proof-tuple p))
  :rule-classes :forward-chaining)

(defthm cd7-proof-finalize-parses
  (let ((proof (cd7-proof-finalize init-res c e random-scalars undisclosed-messages commitments
                                   commitment-rands s-tildes)))
    (implies (not (equal proof :invalid))
             (equal (octets-to-proof proof)
                    (cd7-finalize-tuple init-res c e random-scalars undisclosed-messages
                                        commitments commitment-rands s-tildes))))
  :hints (("Goal" :in-theory (disable cd7-finalize-tuple proof-to-octets valid-proof-tuple
                                      octets-to-proof mm-valid-message-vector))))

(defthm cd7-core-proof-gen-result
  (let ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                 commitment-indexes precomputed-rands api-id rng)))
    (implies (not (mm-failp res))
             (let ((cm (mm-select messages commitment-indexes))
                   (cr (if (eq precomputed-rands :none)
                           (mm-calculate-random-scalars (len commitment-indexes) (nth 0 rng))
                         precomputed-rands)))
               (and (equal (car (cadr res)) cm)
                    (equal (cadr (cadr res)) cr)
                    (equal (nth 8 (octets-to-proof (car res)))
                           (mm-compute-commitments cm cr api-id))))))
  :hints (("Goal" :in-theory (disable mm-core-verify mm-compute-commitments mm-octets-to-signature
                                      cd7-proof-init cd7-proof-challenge-calculate
                                      cd7-proof-finalize mm-calculate-random-scalars
                                      mm-complement mm-select octets-to-proof
                                      mm-valid-generators mm-valid-indexes
                                      mm-valid-message-vector))))

(defthm cd7-proof-gen-commitments
  (let* ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*))
         (commitment-indexes (cadr (mm-disclosure-indexes message-disclosures (len messages))))
         (res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             precomputed-rands rng))
         (committed-messages (mm-select message-scalars commitment-indexes))
         (commitment-rands (if (eq precomputed-rands :none)
                               (mm-calculate-random-scalars (len commitment-indexes) (nth 0 rng))
                             precomputed-rands)))
    (implies (not (mm-failp res))
             (and (equal (car (cadr res)) committed-messages)
                  (equal (cadr (cadr res)) commitment-rands)
                  (equal (nth 8 (octets-to-proof (car res)))
                         (mm-compute-commitments committed-messages commitment-rands
                                                 *mm-api-id*)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd7-core-proof-gen-result
                                   (messages (mm-messages-to-scalars messages message-types *mm-api-id*))
                                   (generators (mm-create-generators (+ 1 (len messages)) *mm-api-id*))
                                   (disclosed-indexes (car (mm-disclosure-indexes message-disclosures (len messages))))
                                   (commitment-indexes (cadr (mm-disclosure-indexes message-disclosures (len messages))))
                                   (api-id *mm-api-id*)))
           :in-theory (disable cd7-core-proof-gen-result cd7-core-proof-gen mm-messages-to-scalars
                               mm-disclosure-indexes mm-create-generators
                               (:e mm-create-generators) mm-compute-commitments
                               mm-calculate-random-scalars octets-to-proof mm-select))))

(defthm cd7-proof-gen-succeeded
  (implies (not (mm-failp (cd7-proof-gen pk signature header ph messages message-types
                                         message-disclosures precomputed-rands rng)))
           (and (not (mm-failp (mm-messages-to-scalars messages message-types *mm-api-id*)))
                (not (equal (mm-disclosure-indexes message-disclosures (len messages))
                            :invalid))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable cd7-core-proof-gen mm-messages-to-scalars
                                      mm-disclosure-indexes mm-create-generators))))

(defthm cd7-true-listp-of-calculate-random-scalars
  (true-listp (mm-calculate-random-scalars count random-octets))
  :rule-classes :type-prescription)

(defthm cd7-precompute-then-proof-gen
  (let* ((commitment-indexes (cadr (mm-disclosure-indexes message-disclosures (len messages))))
         (pre (mm-precompute-commitment (mm-select messages commitment-indexes)
                                        commitment-indexes message-types random-octets))
         (res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             (cadr pre) rng)))
    (implies (and (not (mm-failp pre))
                  (not (mm-failp res)))
             (and (equal (nth 8 (octets-to-proof (car res))) (car pre))
                  (equal (cadr (cadr res)) (cadr pre)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd7-proof-gen-commitments
                                   (precomputed-rands
                                    (cadr (mm-precompute-commitment
                                           (mm-select messages (cadr (mm-disclosure-indexes message-disclosures (len messages))))
                                           (cadr (mm-disclosure-indexes message-disclosures (len messages)))
                                           message-types random-octets))))
                        (:instance mm-3-precompute-commitment-original-indexes
                                   (m messages)
                                   (commitment-indexes (cadr (mm-disclosure-indexes message-disclosures (len messages)))))
                        (:instance mm-disclosure-indexes-valid (l (len messages)))
                        (:instance mm-messages-to-scalars-shape (api-id *mm-api-id*))
                        (:instance cd7-proof-gen-succeeded
                                   (precomputed-rands
                                    (cadr (mm-precompute-commitment
                                           (mm-select messages (cadr (mm-disclosure-indexes message-disclosures (len messages))))
                                           (cadr (mm-disclosure-indexes message-disclosures (len messages)))
                                           message-types random-octets)))))
           :in-theory (disable mm-3-precompute-commitment-original-indexes mm-precompute-commitment
                               cd7-proof-gen mm-messages-to-scalars mm-disclosure-indexes
                               mm-disclosure-indexes-valid mm-messages-to-scalars-shape
                               mm-compute-commitments mm-calculate-random-scalars
                               octets-to-proof mm-select mm-valid-indexes))))

(defthm cd7-len-of-compute-commitments-loop
  (implies (not (mm-failp (mm-compute-commitments-loop scalars rands y0 y1)))
           (equal (len (mm-compute-commitments-loop scalars rands y0 y1))
                  (len scalars))))

(defthm cd7-len-of-compute-commitments
  (implies (not (mm-failp (mm-compute-commitments committed-scalars commitment-rands api-id)))
           (equal (len (mm-compute-commitments committed-scalars commitment-rands api-id))
                  (len committed-scalars)))
  :hints (("Goal" :in-theory (disable mm-commitment-generators mm-compute-commitments-loop))))

(defthm cd7-core-proof-gen-shape
  (let ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                 commitment-indexes precomputed-rands api-id rng)))
    (implies
     (not (mm-failp res))
     (let* ((l (len messages))
            (signature-result (mm-octets-to-signature signature))
            (e (nth 1 signature-result))
            (undisclosed-indexes (mm-complement disclosed-indexes l))
            (u (len undisclosed-indexes))
            (n (len commitment-indexes))
            (commitment-rands (if (eq precomputed-rands :none)
                                  (mm-calculate-random-scalars n (nth 0 rng))
                                precomputed-rands))
            (commitments (mm-compute-commitments (mm-select messages commitment-indexes)
                                                 commitment-rands api-id))
            (random-scalars (mm-calculate-random-scalars (+ 5 u) (nth 1 rng)))
            (s-tildes (mm-calculate-random-scalars n (nth 2 rng)))
            (r1 (nth 0 random-scalars))
            (r2 (nth 1 random-scalars))
            (e-tilde (nth 2 random-scalars))
            (r1-tilde (nth 3 random-scalars))
            (r3-tilde (nth 4 random-scalars))
            (m-tildes (mm-slice random-scalars 5 (+ u 4)))
            (init-res (cd7-proof-init pk signature-result generators random-scalars header
                                      messages undisclosed-indexes commitment-indexes s-tildes
                                      api-id))
            (c (cd7-proof-challenge-calculate init-res (mm-select messages disclosed-indexes)
                                              disclosed-indexes commitments commitment-indexes
                                              ph api-id)))
       (and
        ;; the side facts: the signature verifies, r1, r2 nonzero, and
        ;; the parse is a valid proof tuple (so A_bar, B_bar, D and every C_b are points of G1
        ;; other than the identity, and every response is a nonzero scalar)
        (equal (mm-core-verify pk signature generators header messages api-id) :valid)
        (not (equal r1 0))
        (not (equal r2 0))
        (valid-proof-tuple (octets-to-proof (car res)))
        ;; the responses
        (equal (octets-to-proof (car res))
               (list (nth 0 init-res) (nth 1 init-res) (nth 2 init-res)
                     (mod (+ e-tilde (* e c)) *mm-r*)
                     (mod (- r1-tilde (* r1 c)) *mm-r*)
                     (mod (- r3-tilde (* (mm-inverse r2) c)) *mm-r*)
                     (cd7-responses m-tildes (mm-select messages undisclosed-indexes) c)
                     n
                     commitments
                     (cd7-responses s-tildes commitment-rands c)
                     c))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable mm-core-verify mm-compute-commitments mm-octets-to-signature
                                      cd7-proof-init cd7-proof-challenge-calculate
                                      cd7-proof-finalize mm-calculate-random-scalars
                                      mm-complement mm-select octets-to-proof
                                      mm-valid-generators mm-valid-indexes
                                      mm-valid-message-vector cd7-responses mm-slice)
           :use ((:instance cd5-decode-valid
                            (s (car (cd7-core-proof-gen pk signature generators header ph messages
                                                        disclosed-indexes commitment-indexes
                                                        precomputed-rands api-id rng))))))))

;; ---------------------------------------------------------------------------------------------
;; The interface layer is MM-1b's (mm/interface.lisp) with these Core operations
;;
;; cd7-proof-verify (verify.lisp) and cd7-proof-gen restate mm-proof-verify and mm-proof-gen,
;; whose Core operations and octets_to_proof are unconstrained there. The two theorems below
;; are functional instances of mm-1b-proof-verify and mm-1b-proof-gen; their proof
;; obligations include the defining equations of mm-proof-verify and mm-proof-gen for the
;; cd7 functions, so the restatements are exact.

(defthm cd7-mm-1b-proof-verify
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars
                             disclosed-messages
                             (mm-select message-types disclosed-indexes)
                             *mm-api-id*))
         (proof-result (octets-to-proof proof))
         (generators (mm-create-generators (+ l 1) *mm-api-id*)))
    (implies (and (equal (len message-types) l)
                  (mm-valid-message-types message-types)
                  (not (eq indexes :invalid))
                  (equal (len disclosed-messages) (len disclosed-indexes))
                  (equal (len commitments) (len commitment-indexes))
                  (not (mm-failp disclosed-scalars))
                  (not (eq proof-result :invalid))
                  (equal (len (nth 6 proof-result))
                         (- l (len disclosed-indexes)))
                  (equal (nth 7 proof-result) (len commitment-indexes))
                  (equal (nth 8 proof-result) commitments)
                  (not (mm-failp generators)))
             (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                      message-types message-disclosures)
                    (cd7-core-proof-verify pk proof generators header ph disclosed-scalars
                                           disclosed-indexes commitment-indexes commitments
                                           *mm-api-id*))))
  :rule-classes nil
  :hints (("Goal" :use ((:functional-instance mm-1b-proof-verify
                         (mm-proof-verify cd7-proof-verify)
                         (mm-core-proof-verify cd7-core-proof-verify)
                         (mm-octets-to-proof octets-to-proof)
                         (mm-proof-result-m-hats (lambda (pr) (nth 6 pr)))
                         (mm-proof-result-n (lambda (pr) (nth 7 pr)))
                         (mm-proof-result-commitments (lambda (pr) (nth 8 pr)))))
           :in-theory (disable cd7-core-proof-verify octets-to-proof mm-messages-to-scalars
                               mm-create-generators mm-disclosure-indexes))))

(defthm cd7-mm-1b-proof-gen
  (equal (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                        precomputed-rands rng)
         (let ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*)))
           (if (mm-failp message-scalars)
               message-scalars
             (let ((indexes (mm-disclosure-indexes message-disclosures (len messages))))
               (if (eq indexes :invalid)
                   :invalid
                 (let ((generators (mm-create-generators (+ (len messages) 1) *mm-api-id*)))
                   (if (mm-failp generators)
                       generators
                     (cd7-core-proof-gen pk signature generators header ph message-scalars
                                         (car indexes) (cadr indexes) precomputed-rands
                                         *mm-api-id* rng))))))))
  :rule-classes nil
  :hints (("Goal" :use ((:functional-instance mm-1b-proof-gen
                         (mm-proof-gen cd7-proof-gen)
                         (mm-core-proof-gen cd7-core-proof-gen)))
           :in-theory (disable cd7-core-proof-gen mm-messages-to-scalars
                               mm-create-generators mm-disclosure-indexes))))

;; ProofGen returns CoreProofGen's result on messages_to_scalars(messages, message_types),
;; create_generators(L + 1, api_id) and the index vectors of disclosure_indexes, so the
;; CoreProofGen theorems (cd7-core-proof-gen-result, cd7-core-proof-gen-shape) apply to it.
(defthm cd7-proof-gen-is-core-proof-gen
  (let ((res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                            precomputed-rands rng))
        (message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*))
        (indexes (mm-disclosure-indexes message-disclosures (len messages)))
        (generators (mm-create-generators (+ (len messages) 1) *mm-api-id*)))
    (implies (not (mm-failp res))
             (and (not (mm-failp message-scalars))
                  (not (equal indexes :invalid))
                  (not (mm-failp generators))
                  (equal res
                         (cd7-core-proof-gen pk signature generators header ph message-scalars
                                             (car indexes) (cadr indexes) precomputed-rands
                                             *mm-api-id* rng)))))
  :rule-classes nil
  :hints (("Goal" :use cd7-mm-1b-proof-gen
           :in-theory (disable cd7-proof-gen cd7-core-proof-gen mm-messages-to-scalars
                               mm-create-generators mm-disclosure-indexes))))

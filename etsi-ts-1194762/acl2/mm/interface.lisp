; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The mixed-message interface of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A): Sign, Verify, ProofGen, ProofVerify (A.5.5.2-A.5.5.5) and
; PrecomputeCommitment (A.6.1.3), with create_generators, commitment_generators and
; compute_commitments (A.6.1.1) and calculate_random_scalars (A.6.2.1).
;
; MM-1b (the interface is its Core operation after messages_to_scalars):
;  - mm-1b-sign, mm-1b-verify, mm-1b-proof-gen, mm-1b-proof-verify: each operation is its
;    Core operation applied to messages_to_scalars (with the types at the original indexes)
;    and create_generators(L + 1, api_id);
;  - mm-1b-sign-is-bbs12-core-sign, mm-1b-verify-valid-is-bbs12-valid: with MM-1, a
;    signature from Sign is BBS-12's CoreSign on the mapped scalars, and VALID from Verify is
;    VALID from BBS-12's CoreVerify on them;
;  - mm-1b-proof-verify-original-indexes: if the disclosed messages are those of a message
;    vector m at disclosed_indexes, ProofVerify passes CoreProofVerify the scalars of m at
;    those indexes, select(messages_to_scalars(m, message_types), disclosed_indexes);
;  - (messages.lisp) mm-1b-all-octets-is-bbs12-map.
;  Against BBS-15, Annex A's base (bbs15.lisp): mm-1b-all-octets-is-bbs15-map,
;  mm-1b-sign-is-bbs15-core-sign, mm-1b-verify-valid-is-bbs15-valid; the BBS-12 corollaries
;  here are their lemmas.
; MM-3 (validation at the interface):
;  - mm-3-sign-rejects-noncanonical-scalar, mm-3-verify-rejects-noncanonical-scalar,
;    mm-3-proof-gen-rejects-noncanonical-scalar;
;  - mm-3-proof-verify-checks-original-index, mm-3-precompute-commitment-checks-original-index:
;    a disclosed or committed message is checked against the type at its original index;
;  - mm-3-proof-verify-validates-all-types, mm-3-precompute-commitment-validates-all-types:
;    an unknown type anywhere in message_types (also at an unselected index) is rejected;
;  - mm-3-precompute-commitment-original-indexes: PrecomputeCommitment commits to the scalars
;    of the full message vector at commitment_indexes.
;
; Left abstract (unconstrained encapsulated functions): CoreProofGen (A.5.6.4),
; CoreProofVerify (A.5.6.5), octets_to_proof (A.6.2.4.6) and its parsed fields. MM-1b is a
; statement about the interface layer and holds for every definition of them. Randomness is
; an explicit input: RNG for CoreProofGen, RANDOM-OCTETS (the outputs of get_random(48)) for
; PrecomputeCommitment.

(in-package "ETSI-CD")

(include-book "core")

;; ---------------------------------------------------------------------------------------------
;; create_generators, commitment_generators, compute_commitments (A.6.1.1)

;; A.6.1.1 create_generators, the FOR loop for i = i, ..., count; GENERATORS holds the points
;; appended so far and V the current value of v.
(defun mm-create-generators-loop (i count v generators seed-dst generator-dst)
  (declare (xargs :measure (nfix (- (+ 1 (nfix count)) (nfix i)))))
  (if (or (not (natp i)) (not (natp count)) (> i count))
      generators
    (let ((v (mm-expand-message-xmd (append v (mm-i2osp i 8)) seed-dst *mm-expand-len*)))
      (if (eq v :abort)
          :abort
        (let ((g (mm-hash-to-curve-g1 v generator-dst)))
          (if (or (equal g (mm-g1-identity))
                  (equal g (mm-g1-p1))
                  (not (mm-disjoint generators (list g))))
              :invalid
            (mm-create-generators-loop (+ 1 i) count v (append generators (list g))
                                       seed-dst generator-dst)))))))

;; A.6.1.1 create_generators(count, api_id), with the SHA-256 suite's expand_message.
(defun mm-create-generators (count api-id)
  (if (> count (- (expt 2 64) 1))
      :abort
    (let* ((seed-dst (append api-id (mm-ascii "SIG_GENERATOR_SEED_")))
           (generator-dst (append api-id (mm-ascii "SIG_GENERATOR_DST_")))
           (generator-seed (append api-id (mm-ascii "MESSAGE_GENERATOR_SEED")))
           (v (mm-expand-message-xmd generator-seed seed-dst *mm-expand-len*)))
      (if (eq v :abort)
          :abort
        (mm-create-generators-loop 1 count v nil seed-dst generator-dst)))))

;; A.6.1.1 commitment_generators(api_id) = create_generators(2, "COM_DIS_" || api_id).
(defun mm-commitment-generators (api-id)
  (mm-create-generators 2 (append (mm-ascii "COM_DIS_") api-id)))

;; A.6.1.1 compute_commitments, the FOR loop: C = Y_0 * m_b + Y_1 * s_b, INVALID on identity.
(defun mm-compute-commitments-loop (scalars rands y0 y1)
  (if (endp scalars)
      nil
    (let ((c (mm-g1-add (mm-g1-mul y0 (car scalars)) (mm-g1-mul y1 (car rands)))))
      (if (equal c (mm-g1-identity))
          :invalid
        (let ((rest (mm-compute-commitments-loop (cdr scalars) (cdr rands) y0 y1)))
          (if (eq rest :invalid) :invalid (cons c rest)))))))

;; A.6.1.1 compute_commitments(committed_scalars, commitment_rands, api_id).
(defun mm-compute-commitments (committed-scalars commitment-rands api-id)
  (let ((n (len committed-scalars)))
    (if (or (not (equal (len commitment-rands) n))
            (not (mm-valid-scalars commitment-rands)))
        :invalid
      (let ((commitment-gens (mm-commitment-generators api-id)))
        (if (mm-failp commitment-gens)
            commitment-gens
          (mm-compute-commitments-loop committed-scalars commitment-rands
                                       (nth 0 commitment-gens) (nth 1 commitment-gens)))))))

;; A.6.2.1 calculate_random_scalars(count): OS2IP(get_random(expand_len)) mod r, count times.
;; RANDOM-OCTETS is the sequence of get_random outputs.
(defun mm-calculate-random-scalars (count random-octets)
  (if (zp count)
      nil
    (cons (mod (mm-os2ip (car random-octets)) *mm-r*)
          (mm-calculate-random-scalars (- count 1) (cdr random-octets)))))

;; ---------------------------------------------------------------------------------------------
;; Abstract: CoreProofGen (A.5.6.4), CoreProofVerify (A.5.6.5), octets_to_proof (A.6.2.4.6).

(encapsulate
  (((mm-core-proof-gen * * * * * * * * * * *) => *))
  (local (defun mm-core-proof-gen (pk signature generators header ph messages
                                      disclosed-indexes commitment-indexes
                                      precomputed-rands api-id rng)
           (declare (ignore pk signature generators header ph messages disclosed-indexes
                            commitment-indexes precomputed-rands api-id rng))
           :invalid)))

(encapsulate
  (((mm-core-proof-verify * * * * * * * * * *) => *))
  (local (defun mm-core-proof-verify (pk proof generators header ph disclosed-messages
                                         disclosed-indexes commitment-indexes commitments
                                         api-id)
           (declare (ignore pk proof generators header ph disclosed-messages disclosed-indexes
                            commitment-indexes commitments api-id))
           :invalid)))

;; octets_to_proof(proof): a parsed proof or :INVALID; proof_result.m_hats, proof_result.N,
;; proof_result.commitments are its fields.
(encapsulate
  (((mm-octets-to-proof *) => *)
   ((mm-proof-result-m-hats *) => *)
   ((mm-proof-result-n *) => *)
   ((mm-proof-result-commitments *) => *))
  (local (defun mm-octets-to-proof (proof) (declare (ignore proof)) :invalid))
  (local (defun mm-proof-result-m-hats (pr) (declare (ignore pr)) nil))
  (local (defun mm-proof-result-n (pr) (declare (ignore pr)) 0))
  (local (defun mm-proof-result-commitments (pr) (declare (ignore pr)) nil)))

;; ---------------------------------------------------------------------------------------------
;; The interface (A.5.5), with api_id fixed to the profile's (A.5.2.1)

;; A.5.5.2 Sign(SK, PK, header, messages, message_types). "IF message_scalars is INVALID RETURN
;; INVALID"; an ABORT of messages_to_scalars ends the operation and is returned as such.
(defun mm-sign (sk pk header messages message-types)
  (let ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*)))
    (if (mm-failp message-scalars)
        message-scalars
      (let* ((l (len message-scalars))
             (generators (mm-create-generators (+ l 1) *mm-api-id*)))
        (if (mm-failp generators)
            generators
          (mm-core-sign sk pk generators header message-scalars *mm-api-id*))))))

;; A.5.5.3 Verify(PK, signature, header, messages, message_types).
(defun mm-verify (pk signature header messages message-types)
  (let ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*)))
    (if (mm-failp message-scalars)
        message-scalars
      (let* ((l (len message-scalars))
             (generators (mm-create-generators (+ l 1) *mm-api-id*)))
        (if (mm-failp generators)
            generators
          (mm-core-verify pk signature generators header message-scalars *mm-api-id*))))))

;; A.5.5.4 ProofGen(PK, signature, header, ph, messages, message_types, message_disclosures,
;; precomputed_rands); RNG is the randomness CoreProofGen draws.
(defun mm-proof-gen (pk signature header ph messages message-types message-disclosures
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
              (mm-core-proof-gen pk signature generators header ph message-scalars
                                 disclosed-indexes commitment-indexes precomputed-rands
                                 *mm-api-id* rng))))))))

;; A.5.5.5 ProofVerify(PK, proof, header, ph, disclosed_messages, commitments, message_types,
;; message_disclosures).
(defun mm-proof-verify (pk proof header ph disclosed-messages commitments message-types
                           message-disclosures)
  (let ((l (len message-disclosures)))
    (if (or (not (equal (len message-types) l))
            (not (mm-valid-message-types message-types)))
        :invalid
      (let ((indexes (mm-disclosure-indexes message-disclosures l)))
        (if (eq indexes :invalid)
            :invalid
          (let* ((disclosed-indexes (car indexes))
                 (commitment-indexes (cadr indexes))
                 (r (len disclosed-indexes))
                 (n (len commitment-indexes)))
            (if (or (not (equal (len disclosed-messages) r))
                    (not (equal (len commitments) n)))
                :invalid
              (let* ((disclosed-types (mm-select message-types disclosed-indexes))
                     (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                                disclosed-types *mm-api-id*)))
                (if (mm-failp disclosed-scalars)
                    disclosed-scalars
                  (let ((proof-result (mm-octets-to-proof proof)))
                    (cond ((eq proof-result :invalid) :invalid)
                          ((or (not (equal (len (mm-proof-result-m-hats proof-result))
                                           (- l r)))
                               (not (equal (mm-proof-result-n proof-result) n)))
                           :invalid)
                          ((not (equal (mm-proof-result-commitments proof-result) commitments))
                           :invalid)
                          (t
                           (let ((generators (mm-create-generators (+ l 1) *mm-api-id*)))
                             (if (mm-failp generators)
                                 generators
                               (mm-core-proof-verify pk proof generators header ph
                                                     disclosed-scalars disclosed-indexes
                                                     commitment-indexes commitments
                                                     *mm-api-id*)))))))))))))))

;; A.6.1.3 PrecomputeCommitment(committed_messages, commitment_indexes, message_types);
;; RANDOM-OCTETS are the get_random outputs of calculate_random_scalars.
(defun mm-precompute-commitment (committed-messages commitment-indexes message-types
                                                    random-octets)
  (let ((l (len message-types)))
    (if (or (not (mm-valid-message-types message-types))
            (not (mm-valid-indexes commitment-indexes l))
            (not (equal (len committed-messages) (len commitment-indexes))))
        :invalid
      (let ((committed-scalars (mm-messages-to-scalars
                                committed-messages
                                (mm-select message-types commitment-indexes)
                                *mm-api-id*)))
        (if (mm-failp committed-scalars)
            committed-scalars
          (let* ((n (len committed-scalars))
                 (commitment-rands (mm-calculate-random-scalars n random-octets))
                 (commitments (mm-compute-commitments committed-scalars commitment-rands
                                                      *mm-api-id*)))
            (if (mm-failp commitments)
                commitments
              (list commitments commitment-rands))))))))

;; ---------------------------------------------------------------------------------------------
;; Facts used below

;; A.5.2.1: the profile's api_id has 48 octets, so map_dst (74 octets) never makes
;; hash_to_scalar abort.
(defthm mm-len-of-api-id
  (equal (len *mm-api-id*) 48))

(defthm mm-messages-to-scalars-len
  (implies (not (mm-failp (mm-messages-to-scalars messages message-types api-id)))
           (equal (len (mm-messages-to-scalars messages message-types api-id))
                  (len messages)))
  :hints (("Goal" :use mm-messages-to-scalars-shape
           :in-theory (disable mm-messages-to-scalars-shape mm-messages-to-scalars))))

;; With the profile's api_id and at most 2^64 - 2 messages, messages_to_scalars never aborts.
(defthm mm-messages-to-scalars-api-id-not-abort
  (implies (<= (len messages) *mm-max-l*)
           (not (equal (mm-messages-to-scalars messages message-types *mm-api-id*) :abort)))
  :hints (("Goal" :in-theory (disable mm-messages-to-scalars-loop))))

(defthm mm-disclosure-indexes-len
  (implies (and (not (equal (mm-disclosure-indexes message-disclosures l) :invalid))
                (natp l))
           (and (<= (len (car (mm-disclosure-indexes message-disclosures l))) l)
                (<= (len (cadr (mm-disclosure-indexes message-disclosures l))) l)))
  :rule-classes :linear
  :hints (("Goal" :use (mm-disclosure-indexes-valid
                        (:instance mm-valid-indexes-len
                                   (idx (car (mm-disclosure-indexes message-disclosures l))))
                        (:instance mm-valid-indexes-len
                                   (idx (cadr (mm-disclosure-indexes message-disclosures l)))))
           :in-theory (disable mm-disclosure-indexes-valid mm-valid-indexes-len
                               mm-disclosure-indexes))))

(defthm mm-disclosure-indexes-bound
  (implies (not (equal (mm-disclosure-indexes message-disclosures l) :invalid))
           (and (natp l)
                (<= l *mm-max-l*)
                (equal (len message-disclosures) l)))
  :rule-classes nil)

;; ---------------------------------------------------------------------------------------------
;; MM-1b

;; MM-1b (Sign, A.5.5.2). Sign is CoreSign on messages_to_scalars(messages, message_types,
;; api_id) and create_generators(L + 1, api_id), L = Length(messages).
(defthm mm-1b-sign
  (equal (mm-sign sk pk header messages message-types)
         (let ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*)))
           (if (mm-failp message-scalars)
               message-scalars
             (let ((generators (mm-create-generators (+ (len messages) 1) *mm-api-id*)))
               (if (mm-failp generators)
                   generators
                 (mm-core-sign sk pk generators header message-scalars *mm-api-id*))))))
  :hints (("Goal" :in-theory (disable mm-messages-to-scalars mm-create-generators
                                      mm-core-sign))))

;; MM-1b with MM-1. Whenever Sign returns a signature, it is BBS-12's CoreSign on the mapped
;; scalars and the generators.
(defthm mm-1b-sign-is-bbs12-core-sign
  (implies (not (mm-failp (mm-sign sk pk header messages message-types)))
           (equal (mm-sign sk pk header messages message-types)
                  (mm-bbs12-core-sign sk pk
                                      (mm-create-generators (+ (len messages) 1) *mm-api-id*)
                                      header
                                      (mm-messages-to-scalars messages message-types
                                                              *mm-api-id*)
                                      *mm-api-id*)))
  :hints (("Goal" :in-theory (disable mm-messages-to-scalars mm-create-generators
                                      mm-core-sign mm-bbs12-core-sign mm-sign))
          ("Goal'" :use mm-1b-sign)))

;; MM-1b (Verify, A.5.5.3).
(defthm mm-1b-verify
  (equal (mm-verify pk signature header messages message-types)
         (let ((message-scalars (mm-messages-to-scalars messages message-types *mm-api-id*)))
           (if (mm-failp message-scalars)
               message-scalars
             (let ((generators (mm-create-generators (+ (len messages) 1) *mm-api-id*)))
               (if (mm-failp generators)
                   generators
                 (mm-core-verify pk signature generators header message-scalars
                                 *mm-api-id*))))))
  :hints (("Goal" :in-theory (disable mm-messages-to-scalars mm-create-generators
                                      mm-core-verify))))

;; MM-1b with MM-1. If Verify returns VALID, BBS-12's CoreVerify returns VALID on the mapped
;; scalars and the generators.
(defthm mm-1b-verify-valid-is-bbs12-valid
  (implies (equal (mm-verify pk signature header messages message-types) :valid)
           (equal (mm-bbs12-core-verify pk signature
                                        (mm-create-generators (+ (len messages) 1)
                                                              *mm-api-id*)
                                        header
                                        (mm-messages-to-scalars messages message-types
                                                                *mm-api-id*)
                                        *mm-api-id*)
                  :valid))
  :hints (("Goal" :use (mm-1b-verify
                        (:instance mm-1-core-verify-refines-bbs12
                                   (generators (mm-create-generators (+ (len messages) 1)
                                                                     *mm-api-id*))
                                   (messages (mm-messages-to-scalars messages message-types
                                                                     *mm-api-id*))
                                   (api-id *mm-api-id*)))
           :in-theory (disable mm-1b-verify mm-1-core-verify-refines-bbs12 mm-verify
                               mm-messages-to-scalars mm-create-generators mm-core-verify
                               mm-bbs12-core-verify))))

;; MM-1b (ProofGen, A.5.5.4). ProofGen is CoreProofGen on messages_to_scalars(messages,
;; message_types, api_id), the index vectors of disclosure_indexes(message_disclosures, L)
;; and create_generators(L + 1, api_id).
(defthm mm-1b-proof-gen
  (equal (mm-proof-gen pk signature header ph messages message-types message-disclosures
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
                     (mm-core-proof-gen pk signature generators header ph message-scalars
                                        (car indexes) (cadr indexes) precomputed-rands
                                        *mm-api-id* rng))))))))
  :hints (("Goal" :in-theory (disable mm-messages-to-scalars mm-create-generators
                                      mm-disclosure-indexes))))

;; MM-1b (ProofVerify, A.5.5.5). When its input validation and parse checks pass, ProofVerify
;; is CoreProofVerify on messages_to_scalars(disclosed_messages, select(message_types,
;; disclosed_indexes), api_id): each disclosed message is mapped with the type at its
;; original index (mm-3-select-type-at-original-index).
(defthm mm-1b-proof-verify
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars
                             disclosed-messages
                             (mm-select message-types disclosed-indexes)
                             *mm-api-id*))
         (proof-result (mm-octets-to-proof proof))
         (generators (mm-create-generators (+ l 1) *mm-api-id*)))
    (implies (and (equal (len message-types) l)
                  (mm-valid-message-types message-types)
                  (not (eq indexes :invalid))
                  (equal (len disclosed-messages) (len disclosed-indexes))
                  (equal (len commitments) (len commitment-indexes))
                  (not (mm-failp disclosed-scalars))
                  (not (eq proof-result :invalid))
                  (equal (len (mm-proof-result-m-hats proof-result))
                         (- l (len disclosed-indexes)))
                  (equal (mm-proof-result-n proof-result) (len commitment-indexes))
                  (equal (mm-proof-result-commitments proof-result) commitments)
                  (not (mm-failp generators)))
             (equal (mm-proof-verify pk proof header ph disclosed-messages commitments
                                     message-types message-disclosures)
                    (mm-core-proof-verify pk proof generators header ph disclosed-scalars
                                          disclosed-indexes commitment-indexes commitments
                                          *mm-api-id*))))
  :hints (("Goal" :in-theory (disable mm-messages-to-scalars mm-create-generators
                                      mm-disclosure-indexes))))

;; MM-1b (ProofVerify at the original indexes). If the disclosed messages are those of a
;; message vector m at disclosed_indexes and m maps under message_types (as in Sign and
;; ProofGen), ProofVerify is CoreProofVerify on select(messages_to_scalars(m, message_types),
;; disclosed_indexes): the signed scalars at the disclosed indexes.
(defthm mm-1b-proof-verify-original-indexes
  (let* ((l (len m))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (proof-result (mm-octets-to-proof proof))
         (generators (mm-create-generators (+ l 1) *mm-api-id*)))
    (implies (and (equal (len message-disclosures) l)
                  (not (mm-failp (mm-messages-to-scalars m message-types *mm-api-id*)))
                  (not (eq indexes :invalid)))
             (equal (mm-proof-verify pk proof header ph (mm-select m disclosed-indexes)
                                     commitments message-types message-disclosures)
                    (cond ((not (equal (len commitments) (len commitment-indexes))) :invalid)
                          ((eq proof-result :invalid) :invalid)
                          ((or (not (equal (len (mm-proof-result-m-hats proof-result))
                                           (- l (len disclosed-indexes))))
                               (not (equal (mm-proof-result-n proof-result)
                                           (len commitment-indexes))))
                           :invalid)
                          ((not (equal (mm-proof-result-commitments proof-result) commitments))
                           :invalid)
                          ((mm-failp generators) generators)
                          (t (mm-core-proof-verify
                              pk proof generators header ph
                              (mm-select (mm-messages-to-scalars m message-types *mm-api-id*)
                                         disclosed-indexes)
                              disclosed-indexes commitment-indexes commitments
                              *mm-api-id*))))))
  :hints (("Goal" :use ((:instance mm-3-subset-scalars-are-selected-scalars
                                   (types message-types) (api-id *mm-api-id*)
                                   (idx (car (mm-disclosure-indexes message-disclosures
                                                                    (len m)))))
                        (:instance mm-disclosure-indexes-valid (l (len m)))
                        (:instance mm-messages-to-scalars-shape
                                   (messages m) (api-id *mm-api-id*)))
           :in-theory (disable mm-3-subset-scalars-are-selected-scalars
                               mm-disclosure-indexes-valid mm-messages-to-scalars-shape
                               mm-messages-to-scalars mm-create-generators
                               mm-disclosure-indexes))))

;; ---------------------------------------------------------------------------------------------
;; MM-3 at the interface

;; MM-3. A SCALAR message that is not an integer in [0, r-1] makes Sign, Verify and ProofGen
;; return INVALID (no reduction modulo r).
(defthm mm-3-sign-rejects-noncanonical-scalar
  (implies (and (natp i)
                (< i (len messages))
                (equal (nth i message-types) :scalar)
                (not (mm-canonical-scalar (nth i messages)))
                (<= (len messages) *mm-max-l*))
           (equal (mm-sign sk pk header messages message-types) :invalid))
  :hints (("Goal" :use (:instance mm-3-noncanonical-scalar-invalid (api-id *mm-api-id*))
           :in-theory (disable mm-3-noncanonical-scalar-invalid mm-messages-to-scalars))))

(defthm mm-3-verify-rejects-noncanonical-scalar
  (implies (and (natp i)
                (< i (len messages))
                (equal (nth i message-types) :scalar)
                (not (mm-canonical-scalar (nth i messages)))
                (<= (len messages) *mm-max-l*))
           (equal (mm-verify pk signature header messages message-types) :invalid))
  :hints (("Goal" :use (:instance mm-3-noncanonical-scalar-invalid (api-id *mm-api-id*))
           :in-theory (disable mm-3-noncanonical-scalar-invalid mm-messages-to-scalars))))

(defthm mm-3-proof-gen-rejects-noncanonical-scalar
  (implies (and (natp i)
                (< i (len messages))
                (equal (nth i message-types) :scalar)
                (not (mm-canonical-scalar (nth i messages)))
                (<= (len messages) *mm-max-l*))
           (equal (mm-proof-gen pk signature header ph messages message-types
                                message-disclosures precomputed-rands rng)
                  :invalid))
  :hints (("Goal" :use (:instance mm-3-noncanonical-scalar-invalid (api-id *mm-api-id*))
           :in-theory (disable mm-3-noncanonical-scalar-invalid mm-messages-to-scalars))))

;; MM-3 (ProofVerify, subsets). The b-th disclosed message is checked against
;; message_types[disclosed_indexes[b]], its type at the original index: if it does not match
;; that type, ProofVerify returns INVALID.
(defthm mm-3-proof-verify-checks-original-index
  (let ((disclosed-indexes
         (car (mm-disclosure-indexes message-disclosures (len message-disclosures)))))
    (implies (and (natp b)
                  (< b (len disclosed-indexes))
                  (not (mm-message-matches-type (nth b disclosed-messages)
                                                (nth (nth b disclosed-indexes)
                                                     message-types))))
             (equal (mm-proof-verify pk proof header ph disclosed-messages commitments
                                     message-types message-disclosures)
                    :invalid)))
  :hints (("Goal" :use ((:instance mm-3-subset-checked-at-original-index
                                   (sub disclosed-messages) (types message-types)
                                   (idx (car (mm-disclosure-indexes
                                              message-disclosures
                                              (len message-disclosures))))
                                   (api-id *mm-api-id*))
                        (:instance mm-disclosure-indexes-bound
                                   (l (len message-disclosures))))
           :in-theory (disable mm-3-subset-checked-at-original-index mm-messages-to-scalars
                               mm-disclosure-indexes mm-create-generators))))

;; MM-3 (ProofVerify, A.5.3.2.1). The full message_types vector is validated before any subset
;; is selected: an unknown type at any index, disclosed or not, is rejected.
(defthm mm-3-proof-verify-validates-all-types
  (implies (not (mm-valid-message-types message-types))
           (equal (mm-proof-verify pk proof header ph disclosed-messages commitments
                                   message-types message-disclosures)
                  :invalid)))

;; MM-3 (PrecomputeCommitment, subsets). The b-th committed message is checked against
;; message_types[commitment_indexes[b]]: if it does not match, PrecomputeCommitment returns
;; INVALID.
(defthm mm-3-precompute-commitment-checks-original-index
  (implies (and (natp b)
                (< b (len commitment-indexes))
                (not (mm-message-matches-type (nth b committed-messages)
                                              (nth (nth b commitment-indexes) message-types))))
           (equal (mm-precompute-commitment committed-messages commitment-indexes
                                            message-types random-octets)
                  :invalid))
  :hints (("Goal" :use ((:instance mm-3-subset-checked-at-original-index
                                   (sub committed-messages) (types message-types)
                                   (idx commitment-indexes) (b b) (api-id *mm-api-id*))
                        (:instance mm-valid-indexes-len
                                   (idx commitment-indexes) (l (len message-types))))
           :in-theory (disable mm-3-subset-checked-at-original-index mm-valid-indexes-len
                               mm-messages-to-scalars mm-compute-commitments))))

;; MM-3 (PrecomputeCommitment, A.5.3.2.1). An unknown type anywhere in message_types, also at
;; an unselected index or with an empty selection, is rejected.
(defthm mm-3-precompute-commitment-validates-all-types
  (implies (not (mm-valid-message-types message-types))
           (equal (mm-precompute-commitment committed-messages commitment-indexes
                                            message-types random-octets)
                  :invalid)))

;; MM-3 (PrecomputeCommitment, values). For a message vector m that maps under message_types
;; and valid commitment_indexes C, PrecomputeCommitment(select(m, C), C, message_types)
;; commits to select(messages_to_scalars(m, message_types), C): the signed scalars at the
;; original indexes, which CoreProofGen commits to (committed_messages = select(messages,
;; commitment_indexes), A.5.6.4).
(defthm mm-3-precompute-commitment-original-indexes
  (implies (and (not (mm-failp (mm-messages-to-scalars m message-types *mm-api-id*)))
                (mm-valid-indexes commitment-indexes (len m)))
           (equal (mm-precompute-commitment (mm-select m commitment-indexes) commitment-indexes
                                            message-types random-octets)
                  (let* ((committed-scalars
                          (mm-select (mm-messages-to-scalars m message-types *mm-api-id*)
                                     commitment-indexes))
                         (commitment-rands (mm-calculate-random-scalars
                                            (len commitment-indexes) random-octets))
                         (commitments (mm-compute-commitments committed-scalars
                                                              commitment-rands *mm-api-id*)))
                    (if (mm-failp commitments)
                        commitments
                      (list commitments commitment-rands)))))
  :hints (("Goal" :use ((:instance mm-3-subset-scalars-are-selected-scalars
                                   (types message-types) (api-id *mm-api-id*)
                                   (idx commitment-indexes))
                        (:instance mm-messages-to-scalars-shape
                                   (messages m) (api-id *mm-api-id*)))
           :in-theory (disable mm-3-subset-scalars-are-selected-scalars
                               mm-messages-to-scalars-shape mm-messages-to-scalars
                               mm-compute-commitments mm-calculate-random-scalars))))

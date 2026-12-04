; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; EV-C, part 2: facts about the honest prover of Annex A clause A.7.1.11
; that EV-C's proof (completeness.lisp) uses: the message types at the disclosed indexes (the
; disclosed values are octet strings), the commitments of prepare_credential open to the
; committed messages (the date-range prover's input meets RP-3 (c)), the BBS proof of
; bbs_proof is accepted by ProofVerify (CD-9 (b)) and has at most MAX_BBS_PROOF octets.

(in-package "ETSI-CD")

(include-book "present-parse")
(include-book "../../cd9/proof-verify")
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local (in-theory (disable a7-cat-list a7-fail-in a7-var8 a7-var16 a7-var32 a7-uint
                           mm-octetsp)))
(local (in-theory (disable a7-schema-id a7-schema-attributes a7-attr-name a7-attr-kind
                           a7-attr-type-id a7-attr-count a7-attr-bits a7-attr-blind
                           a7-ip-schema a7-ip-pk a7-found-pos a7-found-attr a7-found-idx
                           a7-req-audience a7-req-nonce a7-req-credentials a7-req-plugins
                           a7-creq-issuer-pk a7-creq-schema-digest a7-creq-disclose
                           a7-pe-plugin-id a7-pe-credential a7-pe-attribute a7-pe-params
                           a7-pc-disclosed a7-pc-bbs-proof a7-pc-commitments
                           a7-slot-issuer-params a7-slot-names a7-slot-indexes
                           a7-slot-commitments a7-slot-commitment-rands
                           a7-cred-issuer-params a7-cred-signature a7-cred-messages
                           a7-ci-credential a7-ci-attribute a7-ci-messages
                           a7-cm-index a7-cm-value a7-cm-opening a7-cm-commitment
                           a7-cv-credential a7-cv-attribute a7-cv-indexes a7-cv-commitments)))

;; =============================================================================================
;; The message types at the disclosed indexes are OCTETS
;; =============================================================================================

(local
 (defun ev-rs-ind (i n)
   (if (or (zp i) (zp n))
       (list i n)
     (ev-rs-ind (- i 1) (- n 1)))))

(local
 (defthm ev-nth-repeat-scalar
   (implies (and (natp i) (< i (nfix n)))
            (equal (nth i (a7-repeat-scalar n)) :scalar))
   :hints (("Goal" :induct (ev-rs-ind i n)))))

(local
 (defthm ev-len-repeat-scalar
   (equal (len (a7-repeat-scalar n)) (nfix n))))

;; The type at index j is OCTETS exactly for an Octets attribute.
(local
 (defthm ev-nth-message-types-loop
   (implies (and (integerp o) (ev-counts-pos attrs) (integerp j)
                 (<= o j) (< j (+ o (ev-total attrs))))
            (equal (nth (- j o) (a7-schema-message-types-loop attrs))
                   (if (eq (a7-attr-kind (ev-attr-at-loop attrs j o)) :octets)
                       :octets
                     :scalar)))
   :hints (("Goal" :induct (ev-ao-ind attrs a o)))))

(local
 (defthm ev-nth-message-types-loop-0
   (implies (and (ev-counts-pos attrs) (natp j) (< j (ev-total attrs)))
            (equal (nth j (a7-schema-message-types-loop attrs))
                   (if (eq (a7-attr-kind (ev-attr-at-loop attrs j 0)) :octets)
                       :octets
                     :scalar)))
   :hints (("Goal" :use (:instance ev-nth-message-types-loop (o 0))
            :in-theory (disable ev-nth-message-types-loop)))))

(local
 (defthm ev-integerp-of-member-d-part
   (implies (and (member-equal j (ev-d-part attrs o committed disclose))
                 (integerp o)
                 (ev-counts-pos attrs))
            (integerp j))
   :rule-classes :forward-chaining))

;; find_attribute for the name of an attribute of a valid schema returns that attribute.
(local
 (defthm ev-find-consistent-car-member
   (implies (and (ev-find-consistent attrs schema a o)
                 (member-equal x attrs))
            (equal (a7-found-attr (a7-find-attribute schema (a7-attr-name x))) x))
   :hints (("Goal" :induct (ev-ao-ind attrs a o)
            :in-theory (disable a7-find-attribute)))))

;; Every name of DS names an Octets attribute of SCHEMA.
(defun ev-disclose-octets-p (ds schema)
  (if (endp ds)
      t
    (and (equal (a7-attr-kind (a7-found-attr (a7-find-attribute schema (car ds)))) :octets)
         (ev-disclose-octets-p (cdr ds) schema))))

(local
 (defthm ev-disclose-octets-of-disclose-ok
   (implies (a7-disclose-ok ds schema last)
            (ev-disclose-octets-p ds schema))
   :hints (("Goal" :in-theory (disable a7-find-attribute)))))

(local
 (defthm ev-disclose-octets-member
   (implies (and (ev-disclose-octets-p ds schema)
                 (member-equal name ds))
            (equal (a7-attr-kind (a7-found-attr (a7-find-attribute schema name))) :octets))
   :hints (("Goal" :in-theory (disable a7-find-attribute)))))

;; On a valid schema, an index of the d-part (disclosed names all Octets attributes) has type
;; OCTETS.
(local
 (defthm ev-type-at-d-part
   (implies (and (a7-valid-schema schema)
                 (ev-disclose-octets-p ds schema)
                 (member-equal j (ev-d-part (a7-schema-attributes schema) 0 committed ds)))
            (equal (nth j (a7-schema-message-types schema)) :octets))
   :hints (("Goal"
            :use (ev-find-consistent-of-valid
                  ev-valid-schema-layout
                  (:instance ev-member-d-part (attrs (a7-schema-attributes schema)) (o 0)
                             (disclose ds))
                  (:instance ev-integerp-of-member-d-part (attrs (a7-schema-attributes schema))
                             (o 0) (disclose ds))
                  (:instance ev-attr-at-facts (attrs (a7-schema-attributes schema)) (a 0) (o 0))
                  (:instance ev-disclose-octets-member
                             (name (a7-attr-name (ev-attr-at-loop (a7-schema-attributes schema)
                                                                  j 0))))
                  (:instance ev-find-consistent-car-member
                             (attrs (a7-schema-attributes schema)) (a 0) (o 0)
                             (x (ev-attr-at-loop (a7-schema-attributes schema) j 0)))
                  (:instance ev-nth-message-types-loop-0 (attrs (a7-schema-attributes schema))))
            :in-theory (e/d (a7-schema-message-types)
                            (a7-valid-schema ev-find-consistent-of-valid ev-valid-schema-layout
                             ev-member-d-part ev-integerp-of-member-d-part ev-attr-at-facts
                             ev-disclose-octets-member ev-find-consistent-car-member
                             ev-nth-message-types-loop-0 a7-find-attribute ev-attr-at-loop
                             ev-d-part))))))

;; Every index of d_idx has OCTETS type. The argument depends only on the
;; schema and disclosure names. The requesting verifier checks these fields
;; separately from the request's schema digest.
(defthm ev-type-at-disclosed-index-of-disclose-ok
  (let* ((names (a7-creq-disclose (nth k (a7-req-credentials request))))
         (d-idx (nth 1 (a7-message-indexes request k schema))))
    (implies (and (a7-valid-schema schema)
                  (a7-disclose-ok names schema -1)
                  (member-equal j d-idx))
             (equal (nth j (a7-schema-message-types schema)) :octets)))
  :hints (("Goal"
           :use (ev-message-indexes-offset-form
                 (:instance ev-disclose-octets-of-disclose-ok
                            (ds (a7-creq-disclose (nth k (a7-req-credentials request))))
                            (last -1))
                 (:instance ev-type-at-d-part
                            (committed (a7-committed-attributes request k schema))
                            (ds (a7-creq-disclose (nth k (a7-req-credentials request))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(car-cons cdr-cons nth (:e zp))))))

(defthm ev-type-at-disclosed-index
  (let* ((schema (a7-ip-schema (nth k issuers)))
         (d-idx (nth 1 (a7-message-indexes request k schema))))
    (implies (and (equal (a7-validate-request request issuers) :valid)
                  (a7-valid-schemas issuers)
                  (natp k) (< k (len issuers))
                  (member-equal j d-idx))
             (equal (nth j (a7-schema-message-types schema)) :octets)))
  :hints (("Goal"
           :use (ev-validate-facts ev-valid-schemas-nth
                 (:instance ev-credentials-ok-nth (creqs (a7-req-credentials request)))
                 (:instance ev-type-at-disclosed-index-of-disclose-ok
                            (schema (a7-ip-schema (nth k issuers)))))
           :in-theory (theory 'minimal-theory))))

;; The disclosed values that holder_statements takes: select(messages, d_idx) whose
;; messages_to_scalars with the types at d_idx (all OCTETS) succeeded are octet strings.
(defun ev-all-octets-p (types)
  (if (endp types)
      t
    (and (equal (car types) :octets)
         (ev-all-octets-p (cdr types)))))

(defthm ev-all-octets-of-select-for-disclose-ok
  (let ((names (a7-creq-disclose (nth k (a7-req-credentials request)))))
    (implies (and (a7-valid-schema schema)
                  (a7-disclose-ok names schema -1)
                  (subsetp-equal sub (nth 1 (a7-message-indexes request k schema))))
             (ev-all-octets-p (mm-select (a7-schema-message-types schema) sub))))
  :rule-classes nil
  :hints (("Goal" :induct (len sub)
           :in-theory (disable a7-valid-schema a7-disclose-ok a7-message-indexes
                               ev-message-indexes-offset-form a7-schema-message-types))))

(in-theory (disable ev-type-at-disclosed-index-of-disclose-ok))

(defthm ev-all-octets-of-select
  (implies (and (equal (a7-validate-request request issuers) :valid)
                (a7-valid-schemas issuers)
                (natp k) (< k (len issuers))
                (subsetp-equal sub (nth 1 (a7-message-indexes
                                           request k (a7-ip-schema (nth k issuers))))))
           (ev-all-octets-p (mm-select (a7-schema-message-types
                                        (a7-ip-schema (nth k issuers)))
                                       sub)))
  :hints (("Goal" :induct (len sub)
           :in-theory (disable a7-validate-request a7-valid-schemas a7-message-indexes
                               ev-message-indexes-offset-form a7-schema-message-types))))

(local
 (defthm ev-values-ok-when-scalars-loop
   (implies (and (not (mm-failp (mm-messages-to-scalars-loop vs ts dst)))
                 (ev-all-octets-p ts)
                 (a7-values-short vs)
                 (true-listp vs)
                 (<= (len vs) (len ts)))
            (ev-values-ok vs))
   :hints (("Goal" :induct (mm-messages-to-scalars-loop vs ts dst)
            :in-theory (disable mm-hash-to-scalar)))))

;; The disclosed values of holder_statements are as encode_presentation needs them.
(defthm ev-values-ok-when-scalars
  (implies (and (not (mm-failp (mm-messages-to-scalars vs ts api-id)))
                (ev-all-octets-p ts)
                (a7-values-short vs)
                (true-listp vs))
           (ev-values-ok vs))
  :hints (("Goal" :use (:instance ev-values-ok-when-scalars-loop (dst (mm-map-dst api-id)))
           :in-theory (e/d (mm-messages-to-scalars) (ev-values-ok-when-scalars-loop)))))

;; =============================================================================================
;; The commitments of prepare_credential open to the committed messages
;; =============================================================================================

(local
 (defthm ev-cm-accessors-of-list
   (and (equal (a7-cm-value (list a b c d)) b)
        (equal (a7-cm-opening (list a b c d)) c))
   :hints (("Goal" :in-theory (enable a7-cm-value a7-cm-opening)))))

(local
 (defun ev-nth-ind (b sc rs)
   (if (or (zp b) (endp sc))
       (list b sc rs)
     (ev-nth-ind (- b 1) (cdr sc) (cdr rs)))))

(local
 (defthm ev-compute-commitments-loop-nth
   (implies (and (not (equal (mm-compute-commitments-loop sc rs y0 y1) :invalid))
                 (natp b) (< b (len sc)))
            (equal (nth b (mm-compute-commitments-loop sc rs y0 y1))
                   (mm-g1-add (mm-g1-mul y0 (nth b sc)) (mm-g1-mul y1 (nth b rs)))))
   :hints (("Goal" :induct (ev-nth-ind b sc rs)))))

;; PrecomputeCommitment (A.6.1.3): commitment b is Y0 * m_b + Y1 * s_b for a committed message
;; m_b that is not an octet string (so a canonical scalar of type SCALAR).
(defthm ev-precompute-opens
  (let* ((res (mm-precompute-commitment msgs idx types rng))
         (gens (mm-commitment-generators *mm-api-id*)))
    (implies (and (not (mm-failp res))
                  (natp b) (< b (len idx))
                  (not (mm-octetsp (nth b msgs))))
             (and (mm-canonical-scalar (nth b msgs))
                  (equal (nth b (car res))
                         (mm-g1-add (mm-g1-mul (nth 0 gens) (nth b msgs))
                                    (mm-g1-mul (nth 1 gens) (nth b (cadr res))))))))
  :hints (("Goal"
           :use ((:instance mm-messages-to-scalars-nth (messages msgs)
                            (message-types (mm-select types idx)) (api-id *mm-api-id*)
                            (i b))
                 (:instance mm-messages-to-scalars-shape (messages msgs)
                            (message-types (mm-select types idx)) (api-id *mm-api-id*)))
           :in-theory (e/d (mm-precompute-commitment mm-compute-commitments
                            mm-message-matches-type mm-map-message mm-failp)
                           (mm-messages-to-scalars-nth mm-messages-to-scalars-shape
                            mm-messages-to-scalars mm-compute-commitments-loop
                            mm-commitment-generators mm-calculate-random-scalars)))))

;; The slot of prepare_credential with committed indexes: its commitments and openings are
;; PrecomputeCommitment's.
(local
 (defthm ev-prepare-precompute
   (let* ((slot (a7-prepare-credential credential committed rng))
          (messages (a7-cred-messages credential))
          (types (a7-schema-message-types (a7-ip-schema (a7-cred-issuer-params credential))))
          (pre (mm-precompute-commitment (mm-select messages (a7-slot-indexes slot))
                                         (a7-slot-indexes slot) types rng)))
     (implies (and (not (mm-failp slot))
                   (consp (a7-slot-indexes slot)))
              (and (not (mm-failp pre))
                   (equal (a7-slot-commitments slot) (car pre))
                   (equal (a7-slot-commitment-rands slot) (cadr pre)))))
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-prepare-loop mm-precompute-commitment))))))

(local
 (defthm ev-committed-messages-car
   (let ((msgs (a7-committed-messages idx cmsgs indexes commitments rands)))
     (implies (and (not (equal msgs :invalid)) (consp msgs))
              (let ((j (car idx))
                    (b (cd7-position indexes (car idx))))
                (and (consp idx)
                     (not (mm-octetsp (nth j cmsgs)))
                     (equal (car msgs)
                            (list j (nth j cmsgs) (nth b rands) (nth b commitments)))))))
   :hints (("Goal" :expand ((a7-committed-messages idx cmsgs indexes commitments rands))))))

;; The date prover's input: its message opens its commitment (what RP-3 (c) needs).
(defthm ev-input-message-opens
  (let* ((slot (a7-prepare-credential credential committed rng))
         (input (a7-committed-input slot credential k attribute))
         (msg (nth 0 (a7-ci-messages input)))
         (gens (mm-commitment-generators *mm-api-id*)))
    (implies (and (not (mm-failp slot))
                  (not (equal input :invalid))
                  (consp (a7-ci-messages input)))
             (and (integerp (a7-cm-value msg))
                  (equal (a7-cm-commitment msg)
                         (mm-g1-add (mm-g1-mul (nth 0 gens) (a7-cm-value msg))
                                    (mm-g1-mul (nth 1 gens) (a7-cm-opening msg)))))))
  :hints (("Goal"
           :use (ev-3-honest-view
                 ev-prepare-precompute
                 (:instance ev-committed-messages-car
                            (idx (a7-found-idx (a7-find-attribute
                                                (a7-ip-schema
                                                 (a7-slot-issuer-params
                                                  (a7-prepare-credential credential committed rng)))
                                                attribute)))
                            (cmsgs (a7-cred-messages credential))
                            (indexes (a7-slot-indexes
                                      (a7-prepare-credential credential committed rng)))
                            (commitments (a7-slot-commitments
                                          (a7-prepare-credential credential committed rng)))
                            (rands (a7-slot-commitment-rands
                                    (a7-prepare-credential credential committed rng))))
                 (:instance cd7-position-of-member
                            (x (car (a7-found-idx (a7-find-attribute
                                                   (a7-ip-schema
                                                    (a7-cred-issuer-params credential))
                                                   attribute))))
                            (i (a7-slot-indexes
                                (a7-prepare-credential credential committed rng))))
                 (:instance ev-precompute-opens
                            (msgs (mm-select (a7-cred-messages credential)
                                             (a7-slot-indexes
                                              (a7-prepare-credential credential committed rng))))
                            (idx (a7-slot-indexes
                                  (a7-prepare-credential credential committed rng)))
                            (types (a7-schema-message-types
                                    (a7-ip-schema (a7-cred-issuer-params credential))))
                            (b (cd7-position
                                (a7-slot-indexes (a7-prepare-credential credential committed rng))
                                (car (a7-found-idx (a7-find-attribute
                                                    (a7-ip-schema
                                                     (a7-cred-issuer-params credential))
                                                    attribute)))))))
           :in-theory (e/d (a7-committed-input mm-canonical-scalar)
                           (a7-prepare-credential ev-prepare-precompute
                            ev-committed-messages-car cd7-position-of-member ev-precompute-opens
                            a7-committed-messages a7-find-attribute mm-precompute-commitment
                            a7-view)))))

;; =============================================================================================
;; The BBS proofs of present: accepted by ProofVerify (CD-9 (b)), at most MAX_BBS_PROOF octets
;; =============================================================================================

;; A proof that octets_to_proof parses back: proof_to_octets of its parse.
(defun ev-proof-octets-p (p)
  (and (acl2::unsigned-byte-listp 8 p)
       (not (equal (octets-to-proof p) :invalid))
       (equal (proof-to-octets (octets-to-proof p)) p)))

(local
 (defthm ev-proof-octets-of-finalize
   (let ((p (cd7-proof-finalize init-res c e rs um cms crs st)))
     (implies (not (equal p :invalid))
              (ev-proof-octets-p p)))
   :hints (("Goal" :in-theory (e/d (cd7-proof-finalize) (proof-to-octets octets-to-proof
                                                         valid-proof-tuple
                                                         cd7-finalize-tuple))
            :use ((:instance cd5-decode-encode
                             (p (cd7-finalize-tuple init-res c e rs um cms crs st))))))))

(local
 (defthm ev-proof-octets-of-core-proof-gen
   (let ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                  commitment-indexes precomputed-rands api-id rng)))
     (implies (not (mm-failp res))
              (ev-proof-octets-p (car res))))
   :hints (("Goal" :in-theory (e/d (mm-failp)
                                   (mm-core-verify mm-compute-commitments mm-octets-to-signature
                                    cd7-proof-init cd7-proof-challenge-calculate
                                    cd7-proof-finalize mm-calculate-random-scalars
                                    mm-complement mm-select octets-to-proof
                                    mm-valid-generators mm-valid-indexes
                                    mm-valid-message-vector ev-proof-octets-p))))))

(local
 (defthm ev-proof-octets-of-proof-gen
   (let ((res (cd7-proof-gen pk signature header ph messages message-types message-disclosures
                             precomputed-rands rng)))
     (implies (not (mm-failp res))
              (ev-proof-octets-p (car res))))
   :hints (("Goal" :use cd7-proof-gen-is-core-proof-gen
            :in-theory (disable cd7-proof-gen cd7-core-proof-gen ev-proof-octets-p
                                mm-messages-to-scalars mm-disclosure-indexes
                                mm-create-generators)))))

;; The attempt of bbs_proof (A.7.1.11) whose ProofGen returned the proof.
(defun ev-good-attempt (attempt pk signature header ph messages types states rands attempt-rngs)
  (declare (xargs :measure (nfix (- 5 (nfix attempt)))))
  (if (or (not (natp attempt)) (> attempt 4))
      attempt
    (let ((result (cd7-proof-gen pk signature header ph messages types states rands
                                 (nth (- attempt 1) attempt-rngs))))
      (if (eq result :invalid)
          (ev-good-attempt (+ 1 attempt) pk signature header ph messages types states rands
                           attempt-rngs)
        attempt))))

(local
 (defthm ev-bbs-proof-attempts-witness
   (let* ((i (ev-good-attempt attempt pk signature header ph messages types states rands
                              attempt-rngs))
          (res (cd7-proof-gen pk signature header ph messages types states rands
                              (nth (- i 1) attempt-rngs))))
     (implies (not (mm-failp (a7-bbs-proof-attempts attempt pk signature header ph messages
                                                    types states rands attempt-rngs)))
              (and (not (mm-failp res))
                   (equal (a7-bbs-proof-attempts attempt pk signature header ph messages types
                                                 states rands attempt-rngs)
                          (car res)))))
   :hints (("Goal" :induct (ev-good-attempt attempt pk signature header ph messages types
                                            states rands attempt-rngs)
            :in-theory (e/d (mm-failp) (cd7-proof-gen))))))

;; The proof of bbs_proof for credential k: ProofVerify accepts it with the disclosed messages
;; select(messages, d_idx), the commitments it carries, the schema's types and the states
;; (CD-9 (b) and EV-3' (b)); it parses back.
(defthm ev-bbs-proof-valid
  (let* ((ip (a7-cred-issuer-params cred))
         (schema (a7-ip-schema ip))
         (states (a7-disclosure-states request k schema))
         (mi (a7-message-indexes request k schema))
         (proof (a7-bbs-proof cred ph states rands attempt-rngs)))
    (implies (and (not (mm-failp proof))
                  (a7-valid-schema schema))
             (and (ev-proof-octets-p proof)
                  (equal (cd7-proof-verify (a7-ip-pk ip) proof (a7-credential-header ip) ph
                                           (mm-select (a7-cred-messages cred) (nth 1 mi))
                                           (nth 8 (octets-to-proof proof))
                                           (a7-schema-message-types schema) states)
                         :valid))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ev-bbs-proof-attempts-witness
                            (attempt 1)
                            (pk (a7-ip-pk (a7-cred-issuer-params cred)))
                            (signature (a7-cred-signature cred))
                            (header (a7-credential-header (a7-cred-issuer-params cred)))
                            (messages (a7-cred-messages cred))
                            (types (a7-schema-message-types
                                    (a7-ip-schema (a7-cred-issuer-params cred))))
                            (states (a7-disclosure-states
                                     request k (a7-ip-schema (a7-cred-issuer-params cred))))
                            (rands rands))
                 (:instance ev-proof-octets-of-proof-gen
                            (pk (a7-ip-pk (a7-cred-issuer-params cred)))
                            (signature (a7-cred-signature cred))
                            (header (a7-credential-header (a7-cred-issuer-params cred)))
                            (messages (a7-cred-messages cred))
                            (message-types (a7-schema-message-types
                                            (a7-ip-schema (a7-cred-issuer-params cred))))
                            (message-disclosures (a7-disclosure-states
                                                  request k
                                                  (a7-ip-schema (a7-cred-issuer-params cred))))
                            (precomputed-rands rands)
                            (rng (nth (+ -1 (ev-good-attempt
                                             1 (a7-ip-pk (a7-cred-issuer-params cred))
                                             (a7-cred-signature cred)
                                             (a7-credential-header (a7-cred-issuer-params cred))
                                             ph (a7-cred-messages cred)
                                             (a7-schema-message-types
                                              (a7-ip-schema (a7-cred-issuer-params cred)))
                                             (a7-disclosure-states
                                              request k
                                              (a7-ip-schema (a7-cred-issuer-params cred)))
                                             rands attempt-rngs))
                                      attempt-rngs)))
                 (:instance cd9-b-proof-gen-verify
                            (pk (a7-ip-pk (a7-cred-issuer-params cred)))
                            (signature (a7-cred-signature cred))
                            (header (a7-credential-header (a7-cred-issuer-params cred)))
                            (messages (a7-cred-messages cred))
                            (message-types (a7-schema-message-types
                                            (a7-ip-schema (a7-cred-issuer-params cred))))
                            (message-disclosures (a7-disclosure-states
                                                  request k
                                                  (a7-ip-schema (a7-cred-issuer-params cred))))
                            (precomputed-rands rands)
                            (rng (nth (+ -1 (ev-good-attempt
                                             1 (a7-ip-pk (a7-cred-issuer-params cred))
                                             (a7-cred-signature cred)
                                             (a7-credential-header (a7-cred-issuer-params cred))
                                             ph (a7-cred-messages cred)
                                             (a7-schema-message-types
                                              (a7-ip-schema (a7-cred-issuer-params cred)))
                                             (a7-disclosure-states
                                              request k
                                              (a7-ip-schema (a7-cred-issuer-params cred)))
                                             rands attempt-rngs))
                                      attempt-rngs)))
                 (:instance cd7-proof-gen-is-core-proof-gen
                            (pk (a7-ip-pk (a7-cred-issuer-params cred)))
                            (signature (a7-cred-signature cred))
                            (header (a7-credential-header (a7-cred-issuer-params cred)))
                            (messages (a7-cred-messages cred))
                            (message-types (a7-schema-message-types
                                            (a7-ip-schema (a7-cred-issuer-params cred))))
                            (message-disclosures (a7-disclosure-states
                                                  request k
                                                  (a7-ip-schema (a7-cred-issuer-params cred))))
                            (precomputed-rands rands)
                            (rng (nth (+ -1 (ev-good-attempt
                                             1 (a7-ip-pk (a7-cred-issuer-params cred))
                                             (a7-cred-signature cred)
                                             (a7-credential-header (a7-cred-issuer-params cred))
                                             ph (a7-cred-messages cred)
                                             (a7-schema-message-types
                                              (a7-ip-schema (a7-cred-issuer-params cred)))
                                             (a7-disclosure-states
                                              request k
                                              (a7-ip-schema (a7-cred-issuer-params cred)))
                                             rands attempt-rngs))
                                      attempt-rngs)))
                 (:instance mm-messages-to-scalars-shape
                            (messages (a7-cred-messages cred))
                            (message-types (a7-schema-message-types
                                            (a7-ip-schema (a7-cred-issuer-params cred))))
                            (api-id *mm-api-id*))
                 (:instance ev-3-indexes-are-disclosure-indexes
                            (schema (a7-ip-schema (a7-cred-issuer-params cred))))
                 (:instance ev-header-not-fail (issuer-params (a7-cred-issuer-params cred))))
           :in-theory (e/d (a7-bbs-proof)
                           (ev-bbs-proof-attempts-witness ev-proof-octets-of-proof-gen
                            cd9-b-proof-gen-verify mm-messages-to-scalars-shape
                            ev-3-indexes-are-disclosure-indexes ev-header-not-fail
                            a7-bbs-proof-attempts cd7-proof-gen cd7-core-proof-gen
                            cd7-proof-verify ev-good-attempt a7-disclosure-states
                            a7-message-indexes ev-message-indexes-offset-form
                            mm-messages-to-scalars mm-disclosure-indexes mm-create-generators
                            ev-proof-octets-p a7-valid-schema a7-credential-header
                            ev-header-is-tr mm-compute-commitments octets-to-proof)))))

;; What ProofVerify's acceptance says of the parse: N and Length(m_hats).
(local
 (defthm ev-proof-verify-valid-facts
   (let* ((l (len states))
          (indexes (mm-disclosure-indexes states l))
          (pr (octets-to-proof proof)))
     (implies (equal (cd7-proof-verify pk proof header ph values cms types states) :valid)
              (and (not (equal pr :invalid))
                   (equal (len (nth 6 pr)) (- l (len (car indexes))))
                   (equal (nth 7 pr) (len (cadr indexes)))
                   (equal (len cms) (len (cadr indexes))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp)
                                   (cd7-core-proof-verify mm-create-generators octets-to-proof
                                    mm-messages-to-scalars mm-disclosure-indexes mm-select
                                    mm-valid-message-types))))))

(local
 (defthm ev-valid-proof-tuple-bounds
   (implies (valid-proof-tuple p)
            (and (natp (nth 7 p))
                 (<= (nth 7 p) (len (nth 6 p)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable valid-proof-tuple)))))

;; A proof that ProofVerify accepts with at most 128 messages has at most MAX_BBS_PROOF octets
;; (A.6.2.4.5: 8 + 3P + (4 + U)S + N(P + S) <= 280 + 112 * 128 = 14616 <= 2^14).
(defthm ev-bbs-proof-length
  (let* ((l (len states))
         (indexes (mm-disclosure-indexes states l))
         (pr (octets-to-proof proof)))
    (implies (and (ev-proof-octets-p proof)
                  (equal (cd7-proof-verify pk proof header ph values cms types states) :valid)
                  (<= (len states) 128))
             (and (<= (len proof) *a7-max-bbs-proof*)
                  (not (equal pr :invalid))
                  (equal (nth 7 pr) (len (cadr indexes)))
                  (equal (len cms) (len (cadr indexes))))))
  :rule-classes nil
  :hints (("Goal" :use (ev-proof-verify-valid-facts
                        (:instance cd5-decode-valid (s proof))
                        (:instance cd5-length (p (octets-to-proof proof)))
                        (:instance ev-valid-proof-tuple-bounds (p (octets-to-proof proof))))
           :in-theory (disable cd7-proof-verify cd5-decode-valid cd5-length octets-to-proof
                               proof-to-octets valid-proof-tuple mm-disclosure-indexes))))

;; A valid index vector for L has at most L entries.
(defthm ev-len-of-valid-indexes
  (implies (and (mm-valid-indexes-loop c l) (consp c) (integerp l))
           (<= (len c) (- l (car c))))
  :rule-classes nil)

(defthm ev-len-of-valid-indexes-bound
  (implies (and (mm-valid-indexes-loop c l) (natp l))
           (<= (len c) l))
  :rule-classes :linear
  :hints (("Goal" :use ev-len-of-valid-indexes)))

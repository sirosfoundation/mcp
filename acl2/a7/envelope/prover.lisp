; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.1.11 (prover algorithms): prepare_credential,
; committed_input, holder_statements, bbs_proof and present. Definitions only.
;
; Plugin provers. present takes "provers, a vector of plugin provers, one per entry of
; request.plugins"; provers[p].plugin_id is its identifier and provers[p].prove its procedure.
; The model takes PROVERS as the vector of the provers' plugin_ids and fixes the procedure of
; each: for "date-range/1" it is DateRangeProve (A.7.3.7.4, ../date/plugin.lisp) with the
; prover policy MIN-WINDOW; for every other plugin_id it is a7-other-prove, an unconstrained
; function (A.7.2 and A.7.4 are not modelled here). "A plugin prover holds the prepared state of
; its plugin": the date prover has none beyond its policy.
;
; Randomness is explicit (A.7.1.9, Table A.7.1.9-1: "Prover randomness, from get_random"):
; prepare_credential's PrecomputeCommitment reads RNG; bbs_proof reads ATTEMPT-RNGS, one
; randomness input of ProofGen per attempt ("calls it again with fresh proof masks"); present
; reads BBS-RNGS (one ATTEMPT-RNGS per credential) and PLUGIN-RNGS (one per plugin entry).
; ProofGen is A.5.5.4's (CD-7's model, ../../cd7/proof-gen.lisp, cd7-proof-gen) and
; PrecomputeCommitment A.6.1.3's (../../mm/interface.lisp, mm-precompute-commitment).
; Representation: a slot is (issuer_params names indexes commitments commitment_rands).

(in-package "ETSI-CD")

(include-book "verifier")
(include-book "issuer")
(include-book "../../cd7/proof-gen")

(defun a7-slot-issuer-params (slot) (nth 0 slot))
(defun a7-slot-names (slot) (nth 1 slot))
(defun a7-slot-indexes (slot) (nth 2 slot))
(defun a7-slot-commitments (slot) (nth 3 slot))
(defun a7-slot-commitment-rands (slot) (nth 4 slot))

;; The provers of the plugin_ids other than "date-range/1": unconstrained.
(encapsulate
  (((a7-other-prove * * * * *) => *))
  (local (defun a7-other-prove (plugin-id env-context input params rng)
           (declare (ignore plugin-id env-context input params rng))
           :invalid)))

;; provers[p].prove(env_context, input, params) (Table A.7.1.9-2).
(defun a7-plugin-prove (min-window plugin-id env-context input params rng)
  (if (equal plugin-id *dr-plugin-id*)
      (dr-date-range-prove min-window env-context input params rng)
    (a7-other-prove plugin-id env-context input params rng)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.11 prepare_credential(credential, committed)
;;
;;   (issuer_params, signature, messages) = credential; (pk, schema) = issuer_params
;;   names = (); indexes = ()
;;   FOR a: IF subset((attributes[a].name), committed)
;;     (pos, attr, idx) = find_attribute(schema, attributes[a].name)
;;     IF attr.kind != Scalars: RETURN INVALID
;;     names.append(attr.name); indexes = concat(indexes, idx)
;;   // Unknown or repeated names
;;   IF Length(names) != Length(committed): RETURN INVALID
;;   IF Length(indexes) == 0: RETURN (issuer_params, names, (), (), ())
;;   result = PrecomputeCommitment(select(messages, indexes), indexes,
;;                                 schema_message_types(schema))
;;   IF result is INVALID: RETURN INVALID
;;   (commitments, commitment_rands) = result
;;   IF Length(commitments) != Length(indexes) OR Length(commitment_rands) != Length(indexes):
;;     RETURN INVALID
;;   RETURN (issuer_params, names, indexes, commitments, commitment_rands)

;; The FOR a loop: (names indexes), or :INVALID.
(defun a7-prepare-loop (attributes schema committed names indexes)
  (declare (xargs :measure (acl2-count attributes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp attributes)
      (list names indexes)
    (if (member-equal (a7-attr-name (car attributes)) committed)
        (let* ((found (a7-find-attribute schema (a7-attr-name (car attributes))))
               (attr (a7-found-attr found)))
          (if (not (eq (a7-attr-kind attr) :scalars))
              :invalid
            (a7-prepare-loop (cdr attributes) schema committed
                             (append names (list (a7-attr-name attr)))
                             (append indexes (a7-found-idx found)))))
      (a7-prepare-loop (cdr attributes) schema committed names indexes))))

(defun a7-prepare-credential (credential committed rng)
  (let* ((issuer-params (a7-cred-issuer-params credential))
         (messages (a7-cred-messages credential))
         (schema (a7-ip-schema issuer-params))
         (loop (a7-prepare-loop (a7-schema-attributes schema) schema committed nil nil)))
    (if (eq loop :invalid)
        :invalid
      (let ((names (nth 0 loop))
            (indexes (nth 1 loop)))
        (cond ((not (equal (len names) (len committed))) :invalid)
              ((equal (len indexes) 0) (list issuer-params names nil nil nil))
              (t
               (let ((result (mm-precompute-commitment (mm-select messages indexes) indexes
                                                       (a7-schema-message-types schema) rng)))
                 (if (mm-failp result)
                     result
                   (let ((commitments (nth 0 result))
                         (commitment-rands (nth 1 result)))
                     (if (or (not (equal (len commitments) (len indexes)))
                             (not (equal (len commitment-rands) (len indexes))))
                         :invalid
                       (list issuer-params names indexes commitments
                             commitment-rands)))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.11 committed_input(slot, credential, k, attribute)
;;
;;   (issuer_params, names, indexes, commitments, commitment_rands) = slot
;;   found = find_attribute(issuer_params.schema, attribute)
;;   IF found is NONE OR NOT subset((attribute), names): RETURN INVALID
;;   (pos, attr, idx) = found
;;   FOR i: j = idx[i]
;;     IF is_octets(credential.messages[j]): RETURN INVALID
;;     b = position(indexes, j)
;;     messages.append((j, credential.messages[j], commitment_rands[b], commitments[b]))
;;   RETURN (k, attr, messages)

(defun a7-committed-messages (idx cmsgs indexes commitments commitment-rands)
  (declare (xargs :measure (acl2-count idx)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp idx)
      nil
    (let ((j (car idx)))
      (if (mm-octetsp (nth j cmsgs))
          :invalid
        (let ((more (a7-committed-messages (cdr idx) cmsgs indexes commitments
                                           commitment-rands))
              (b (cd7-position indexes j)))
          (if (eq more :invalid)
              :invalid
            (cons (list j (nth j cmsgs) (nth b commitment-rands) (nth b commitments))
                  more)))))))

(defun a7-committed-input (slot credential k attribute)
  (let* ((issuer-params (a7-slot-issuer-params slot))
         (found (a7-find-attribute (a7-ip-schema issuer-params) attribute)))
    (if (or (eq found :none) (not (member-equal attribute (a7-slot-names slot))))
        :invalid
      (let ((messages (a7-committed-messages (a7-found-idx found) (a7-cred-messages credential)
                                             (a7-slot-indexes slot)
                                             (a7-slot-commitments slot)
                                             (a7-slot-commitment-rands slot))))
        (if (eq messages :invalid)
            :invalid
          (list k (a7-found-attr found) messages))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.11 holder_statements(request, credentials, slots)
;;
;;   IF Length(slots) != Length(credentials): RETURN INVALID
;;   FOR k: (issuer_params, signature, messages) = credentials[k]
;;     (c_idx, d_idx) = message_indexes(request, k, issuer_params.schema)
;;     IF slots[k].issuer_params != issuer_params OR slots[k].indexes != c_idx: RETURN INVALID
;;     values = select(messages, d_idx)
;;     FOR d: IF is_octets(values[d]) AND Length(values[d]) > MAX_ATTR_LEN: RETURN INVALID
;;     scalars = disclosed_scalars(issuer_params, d_idx, values); IF INVALID: RETURN INVALID
;;     cstmts.append(credential_statement(issuer_params, d_idx, scalars, c_idx,
;;                                        slots[k].commitments))
;;     disclosed_values.append(values)
;;   request_ctx = request_context(request); env = envelope_statement(request_ctx, cstmts)
;;   RETURN (env, disclosed_values)
;; An ABORT of request_context, credential_statement or envelope_statement (A.7.1.2: u8, u16,
;; var8 abort on oversized values) is returned as such (A.2.1).

(defun a7-values-short (values)
  (if (endp values)
      t
    (and (not (and (mm-octetsp (car values)) (> (len (car values)) *a7-max-attr-len*)))
         (a7-values-short (cdr values)))))

;; The FOR k loop: (cstmts disclosed_values), or a failure.
(defun a7-holder-loop (k credentials slots request)
  (declare (xargs :measure (acl2-count credentials)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp credentials)
      (list nil nil)
    (let* ((cred (car credentials))
           (slot (car slots))
           (issuer-params (a7-cred-issuer-params cred))
           (indexes (a7-message-indexes request k (a7-ip-schema issuer-params)))
           (c-idx (nth 0 indexes))
           (d-idx (nth 1 indexes)))
      (if (or (not (equal (a7-slot-issuer-params slot) issuer-params))
              (not (equal (a7-slot-indexes slot) c-idx)))
          :invalid
        (let ((values (mm-select (a7-cred-messages cred) d-idx)))
          (if (not (a7-values-short values))
              :invalid
            (let ((scalars (a7-disclosed-scalars issuer-params d-idx values)))
              (if (mm-failp scalars)
                  scalars
                (let ((cstmt (a7-credential-statement issuer-params d-idx scalars c-idx
                                                      (a7-slot-commitments slot))))
                  (if (mm-failp cstmt)
                      cstmt
                    (let ((more (a7-holder-loop (+ 1 k) (cdr credentials) (cdr slots)
                                                request)))
                      (if (mm-failp more)
                          more
                        (list (cons cstmt (nth 0 more))
                              (cons values (nth 1 more)))))))))))))))

(defun a7-holder-statements (request credentials slots)
  (if (not (equal (len slots) (len credentials)))
      :invalid
    (let ((loop (a7-holder-loop 0 credentials slots request)))
      (if (mm-failp loop)
          loop
        (let ((request-ctx (a7-request-context request)))
          (if (mm-failp request-ctx)
              request-ctx
            (let ((env (a7-envelope-statement request-ctx (nth 0 loop))))
              (if (mm-failp env)
                  env
                (list env (nth 1 loop))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.11 bbs_proof(credential, ph, message_disclosures, commitment_rands)
;;
;;   (issuer_params, signature, messages) = credential; (pk, schema) = issuer_params
;;   header = credential_header(issuer_params); types = schema_message_types(schema)
;;   FOR attempt IN 1 UP TO 4
;;     result = ProofGen(pk, signature, header, ph, messages, types, message_disclosures,
;;                       commitment_rands)
;;     IF result is not INVALID: (proof, add_zkp_info) = result; RETURN proof
;;   RETURN INVALID
;;
;; "If ProofGen aborts, bbs_proof aborts". ATTEMPT-RNGS holds the randomness of the four calls.

(defun a7-bbs-proof-attempts (attempt pk signature header ph messages types states rands
                                      attempt-rngs)
  (declare (xargs :measure (nfix (- 5 (nfix attempt)))
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (or (not (natp attempt)) (> attempt 4))
      :invalid
    (let ((result (cd7-proof-gen pk signature header ph messages types states rands
                                 (nth (- attempt 1) attempt-rngs))))
      (cond ((eq result :abort) :abort)
            ((not (eq result :invalid)) (nth 0 result))
            (t (a7-bbs-proof-attempts (+ 1 attempt) pk signature header ph messages types
                                      states rands attempt-rngs))))))

(defun a7-bbs-proof (credential ph message-disclosures commitment-rands attempt-rngs)
  (let* ((issuer-params (a7-cred-issuer-params credential))
         (schema (a7-ip-schema issuer-params))
         (header (a7-credential-header issuer-params)))
    (if (mm-failp header)
        header
      (a7-bbs-proof-attempts 1 (a7-ip-pk issuer-params) (a7-cred-signature credential) header
                             ph (a7-cred-messages credential)
                             (a7-schema-message-types schema) message-disclosures
                             commitment-rands attempt-rngs))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.11 present(request, credentials, slots, provers)
;;
;;   issuers = (credentials[k].issuer_params for each k)
;;   IF validate_request(request, issuers) is INVALID: RETURN INVALID
;;   IF Length(provers) != Length(request.plugins): RETURN INVALID
;;   FOR p: IF provers[p].plugin_id != request.plugins[p].plugin_id: RETURN INVALID
;;   statements = holder_statements(request, credentials, slots); IF INVALID: RETURN INVALID
;;   (env, disclosed_values) = statements
;;   ph = presentation_header(request)
;;   // BBS proofs, independent of every plugin
;;   FOR k: states = disclosure_states(request, k, issuers[k].schema)
;;     proof = bbs_proof(credentials[k], ph, states, slots[k].commitment_rands)
;;     IF proof is INVALID: RETURN INVALID
;;     parsed = octets_to_proof(proof)
;;     IF parsed is INVALID OR parsed.commitments != slots[k].commitments: RETURN INVALID
;;     bbs_proofs.append(proof)
;;   // Plugin proofs, in request order
;;   FOR p: (plugin_id, k, attribute, params) = request.plugins[p]
;;     input = committed_input(slots[k], credentials[k], k, attribute); IF INVALID: RETURN INVALID
;;     env_context = (request.nonce, env, p)
;;     proof = provers[p].prove(env_context, input, params)
;;     IF proof is INVALID OR Length(proof) > MAX_PLUGIN_PROOF: RETURN INVALID
;;     plugin_ids.append(plugin_id); plugin_proofs.append(proof)
;;   RETURN encode_presentation(disclosed_values, bbs_proofs, plugin_ids, plugin_proofs)
;;
;; present does not test Length(slots) != Length(credentials): holder_statements makes that
;; test, before slots is used.

(defun a7-issuers-of (credentials)
  (if (endp credentials)
      nil
    (cons (a7-cred-issuer-params (car credentials)) (a7-issuers-of (cdr credentials)))))

(defun a7-provers-match (provers pes)
  (if (endp provers)
      t
    (and (equal (car provers) (a7-pe-plugin-id (car pes)))
         (a7-provers-match (cdr provers) (cdr pes)))))

;; The BBS loop: the BBS proofs, or a failure.
(defun a7-present-bbs (k credentials slots issuers request ph bbs-rngs)
  (declare (xargs :measure (acl2-count credentials)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp credentials)
      nil
    (let* ((states (a7-disclosure-states request k (a7-ip-schema (car issuers))))
           (proof (a7-bbs-proof (car credentials) ph states
                                (a7-slot-commitment-rands (car slots)) (car bbs-rngs))))
      (if (mm-failp proof)
          proof
        (let ((parsed (octets-to-proof proof)))
          (if (or (eq parsed :invalid)
                  (not (equal (nth 8 parsed) (a7-slot-commitments (car slots)))))
              :invalid
            (let ((more (a7-present-bbs (+ 1 k) (cdr credentials) (cdr slots) (cdr issuers)
                                        request ph (cdr bbs-rngs))))
              (if (mm-failp more)
                  more
                (cons proof more)))))))))

;; The plugin loop, from P over PES = request.plugins[p..], PROVERS = provers[p..] and
;; PLUGIN-RNGS: the plugin proofs, or a failure (plugin_ids is the entries' plugin_ids).
(defun a7-present-plugins (min-window p pes provers credentials slots nonce env plugin-rngs)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes)
      nil
    (let* ((pe (car pes))
           (k (a7-pe-credential pe))
           (input (a7-committed-input (nth k slots) (nth k credentials) k (a7-pe-attribute pe))))
      (if (eq input :invalid)
          :invalid
        (let* ((env-context (a7-env-context nonce env p))
               (proof (a7-plugin-prove min-window (car provers) env-context input
                                       (a7-pe-params pe) (car plugin-rngs))))
          (cond ((eq proof :abort) :abort)
                ((or (eq proof :invalid) (> (len proof) *a7-max-plugin-proof*)) :invalid)
                (t (let ((more (a7-present-plugins min-window (+ 1 p) (cdr pes) (cdr provers)
                                                   credentials slots nonce env
                                                   (cdr plugin-rngs))))
                     (if (mm-failp more)
                         more
                       (cons proof more))))))))))

(defun a7-plugin-ids (pes)
  (if (endp pes)
      nil
    (cons (a7-pe-plugin-id (car pes)) (a7-plugin-ids (cdr pes)))))

(defun a7-present (min-window request credentials slots provers bbs-rngs plugin-rngs)
  (let ((issuers (a7-issuers-of credentials)))
    (cond ((eq (a7-validate-request request issuers) :invalid) :invalid)
          ((not (equal (len provers) (len (a7-req-plugins request)))) :invalid)
          ((not (a7-provers-match provers (a7-req-plugins request))) :invalid)
          (t
           (let ((statements (a7-holder-statements request credentials slots)))
             (if (mm-failp statements)
                 statements
               (let* ((env (nth 0 statements))
                      (disclosed-values (nth 1 statements))
                      (ph (a7-presentation-header request)))
                 (if (mm-failp ph)
                     ph
                   (let ((bbs-proofs (a7-present-bbs 0 credentials slots issuers request ph
                                                     bbs-rngs)))
                     (if (mm-failp bbs-proofs)
                         bbs-proofs
                       (let ((plugin-proofs (a7-present-plugins
                                             min-window 0 (a7-req-plugins request) provers
                                             credentials slots (a7-req-nonce request)
                                             env plugin-rngs)))
                         (if (mm-failp plugin-proofs)
                             plugin-proofs
                           (a7-encode-presentation disclosed-values bbs-proofs
                                                   (a7-plugin-ids (a7-req-plugins request))
                                                   plugin-proofs)))))))))))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.1.12 (verifier algorithms): the plugin registry,
; verifier_check_request, verifier_statements and verify_presentation. Definitions only.
;
; Registry. "The verifier has a registry of plugin verifiers, with at most one plugin verifier
; per plugin_id"; registry is "a table that maps each plugin_id to its plugin verifier". The
; model takes REGISTRY as the list of the plugin_ids the table maps ("registry[plugin_id] is
; NONE" is non-membership) and fixes the verifier of each: for "date-range/1" it is the date
; instance (DateRangeCheckRequest, DateRangeVerify, A.7.3.7.5, ../date/plugin.lisp), as Table
; A.7.1.9-3 registers it; for every other plugin_id it is a7-other-check-request and
; a7-other-verify, unconstrained functions (A.7.2 and A.7.4 are not modelled here), so a
; theorem about verify_presentation holds whatever those verifiers compute. The plugin
; verifiers are deterministic functions of their inputs (DateRangeVerify "is deterministic";
; the model gives the other verifiers no randomness input).
;
; ProofVerify is A.5.5.5's (CD-7's model, ../../cd7/verify.lisp, cd7-proof-verify: the
; function CD-9 and CD-10 are about); position(I, x) is A.2.2's (cd7-position).

(in-package "ETSI-CD")

(include-book "presentation")
(include-book "../date/plugin")
(include-book "../../cd7/verify")
(include-book "../../cd10/extract")

;; The verifiers of the plugin_ids other than "date-range/1": unconstrained.
(encapsulate
  (((a7-other-check-request * * *) => *)
   ((a7-other-verify * * * * *) => *))
  (local (defun a7-other-check-request (plugin-id attribute params)
           (declare (ignore plugin-id attribute params))
           :invalid))
  (local (defun a7-other-verify (plugin-id env-context view params proof)
           (declare (ignore plugin-id env-context view params proof))
           :invalid)))

;; registry[plugin_id].check_request(attribute, params) (Table A.7.1.9-2).
(defun a7-plugin-check-request (plugin-id attribute params)
  (if (equal plugin-id *dr-plugin-id*)
      (dr-date-range-check-request attribute params)
    (a7-other-check-request plugin-id attribute params)))

;; registry[plugin_id].verify(env_context, view, params, proof) (Table A.7.1.9-2).
(defun a7-plugin-verify (plugin-id env-context view params proof)
  (if (equal plugin-id *dr-plugin-id*)
      (dr-date-range-verify env-context view params proof)
    (a7-other-verify plugin-id env-context view params proof)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.12 verifier_check_request(issuers, request)
;;
;;   IF validate_request(request, issuers) is INVALID: RETURN INVALID
;;   FOR p: (plugin_id, k, attribute, params) = request.plugins[p]
;;     IF registry[plugin_id] is NONE: RETURN INVALID
;;     (pos, attr, idx) = find_attribute(issuers[k].schema, attribute)
;;     IF registry[plugin_id].check_request(attr, params) is INVALID: RETURN INVALID
;;   RETURN VALID
;;
;; An ABORT of a check_request is returned as such (A.2.1).

(defun a7-check-entries (registry issuers pes)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes)
      :valid
    (let* ((pe (car pes))
           (plugin-id (a7-pe-plugin-id pe)))
      (if (not (member-equal plugin-id registry))
          :invalid
        (let* ((found (a7-find-attribute (a7-ip-schema (nth (a7-pe-credential pe) issuers))
                                         (a7-pe-attribute pe)))
               (res (a7-plugin-check-request plugin-id (a7-found-attr found) (a7-pe-params pe))))
          (cond ((eq res :abort) :abort)
                ((eq res :invalid) :invalid)
                (t (a7-check-entries registry issuers (cdr pes)))))))))

(defun a7-verifier-check-request (registry issuers request)
  (if (eq (a7-validate-request request issuers) :invalid)
      :invalid
    (a7-check-entries registry issuers (a7-req-plugins request))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.12 verifier_statements(issuers, request, parsed)
;;
;;   (parsed_credentials, plugin_proofs) = parsed
;;   FOR k IN 0 UP TO Length(issuers) - 1
;;     (disclosed, bbs_proof, commitments) = parsed_credentials[k]
;;     (c_idx, d_idx) = message_indexes(request, k, issuers[k].schema)
;;     scalars = disclosed_scalars(issuers[k], d_idx, disclosed)
;;     IF scalars is INVALID: RETURN INVALID
;;     cstmts.append(credential_statement(issuers[k], d_idx, scalars, c_idx, commitments))
;;   request_ctx = request_context(request)
;;   env = envelope_statement(request_ctx, cstmts)
;;   FOR p: (plugin_id, k, attribute, params) = request.plugins[p]
;;     (pos, attr, idx) = find_attribute(issuers[k].schema, attribute)
;;     (c_idx, d_idx) = message_indexes(request, k, issuers[k].schema)
;;     view_commitments = ()
;;     FOR i: b = position(c_idx, idx[i])
;;            view_commitments.append(parsed_credentials[k].commitments[b])
;;     views.append((k, attr, idx, view_commitments))
;;   RETURN (env, views)
;; request is "such that verifier_check_request(issuers, request) is VALID" (input condition),
;; so find_attribute finds the attribute and idx lies in c_idx; the text has no checks
;; "IF found is NONE" or "IF NOT subset((idx[i]), c_idx)". The model is total: for a NONE that
;; the input condition excludes, the destructuring gives NIL fields (a7-found-attr,
;; a7-found-idx of :NONE).
;; An ABORT of disclosed_scalars, credential_statement, request_context or envelope_statement
;; (A.7.1.2: u8, u16, var8 abort on oversized values, e.g. an issuer key longer than 255
;; octets, which validate_request does not check) is returned as such (A.2.1).

;; The FOR k loop from K over ISSUERS = issuers[k..] and PCS = parsed_credentials[k..]:
;; the credential statements, or a failure.
(defun a7-verifier-cstmts (k issuers pcs request)
  (declare (xargs :measure (acl2-count issuers)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp issuers)
      nil
    (let* ((ip (car issuers))
           (pc (car pcs))
           (indexes (a7-message-indexes request k (a7-ip-schema ip)))
           (c-idx (nth 0 indexes))
           (d-idx (nth 1 indexes))
           (scalars (a7-disclosed-scalars ip d-idx (a7-pc-disclosed pc))))
      (if (mm-failp scalars)
          scalars
        (let ((cstmt (a7-credential-statement ip d-idx scalars c-idx (a7-pc-commitments pc))))
          (if (mm-failp cstmt)
              cstmt
            (let ((more (a7-verifier-cstmts (+ 1 k) (cdr issuers) (cdr pcs) request)))
              (if (mm-failp more)
                  more
                (cons cstmt more)))))))))

;; The inner FOR i loop: the commitments at the message indexes IDX.
(defun a7-view-commitments (idx c-idx commitments)
  (if (endp idx)
      nil
    (cons (nth (cd7-position c-idx (car idx)) commitments)
          (a7-view-commitments (cdr idx) c-idx commitments))))

;; The FOR p loop: the views.
(defun a7-verifier-views (pes issuers pcs request)
  (if (endp pes)
      nil
    (let* ((pe (car pes))
           (k (a7-pe-credential pe))
           (schema (a7-ip-schema (nth k issuers)))
           (found (a7-find-attribute schema (a7-pe-attribute pe)))
           (attr (a7-found-attr found))
           (idx (a7-found-idx found))
           (c-idx (nth 0 (a7-message-indexes request k schema)))
           (vc (a7-view-commitments idx c-idx (a7-pc-commitments (nth k pcs)))))
      (cons (list k attr idx vc)
            (a7-verifier-views (cdr pes) issuers pcs request)))))

(defun a7-verifier-statements (issuers request parsed)
  (let* ((pcs (nth 0 parsed))
         (cstmts (a7-verifier-cstmts 0 issuers pcs request)))
    (if (mm-failp cstmts)
        cstmts
      (let ((request-ctx (a7-request-context request)))
        (if (mm-failp request-ctx)
            request-ctx
          (let ((env (a7-envelope-statement request-ctx cstmts)))
            (if (mm-failp env)
                env
              (list env (a7-verifier-views (a7-req-plugins request) issuers pcs request)))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.12 verify_presentation(issuers, request, presentation)
;;
;;   IF verifier_check_request(issuers, request) is INVALID: RETURN INVALID
;;   parsed = parse_presentation(presentation, issuers, request); IF INVALID: RETURN INVALID
;;   (parsed_credentials, plugin_proofs) = parsed
;;   ph = presentation_header(request)
;;   // BBS proofs, over the commitments that they carry
;;   FOR k: (values, bbs_proof, commitments) = parsed_credentials[k]; (pk, schema) = issuers[k]
;;     result = ProofVerify(pk, bbs_proof, credential_header(issuers[k]), ph, values,
;;                          commitments, schema_message_types(schema),
;;                          disclosure_states(request, k, schema))
;;     IF result != VALID: RETURN INVALID
;;     pairs = ((request.credentials[k].disclose[d], values[d]) for each d)
;;     disclosed.append(pairs)
;;   // Statements and plugin proofs, over the same commitments
;;   statements = verifier_statements(issuers, request, parsed); IF INVALID: RETURN INVALID
;;   (env, views) = statements
;;   FOR p: (plugin_id, k, attribute, params) = request.plugins[p]
;;     env_context = (request.nonce, env, p)
;;     output = registry[plugin_id].verify(env_context, views[p], params, plugin_proofs[p])
;;     IF output is INVALID: RETURN INVALID
;;     outputs.append(output)
;;   RETURN (disclosed, outputs)
;;
;; An ABORT of a subroutine is returned as such (A.2.1). A failure of credential_header,
;; presentation_header, request_context, credential_statement or envelope_statement is returned
;; as such (the text does not handle encode_schema's INVALID, which validate_request
;; excludes by checking valid_schema).

(defun a7-pairs (names values)
  (if (endp values)
      nil
    (cons (list (car names) (car values)) (a7-pairs (cdr names) (cdr values)))))

;; The BBS loop, from K over ISSUERS = issuers[k..] and PCS = parsed_credentials[k..]: the
;; disclosed pairs, or a failure.
(defun a7-verify-bbs-proofs (k issuers pcs request ph)
  (declare (xargs :measure (acl2-count issuers)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp issuers)
      nil
    (let* ((ip (car issuers))
           (pc (car pcs))
           (schema (a7-ip-schema ip))
           (values (a7-pc-disclosed pc))
           (header (a7-credential-header ip)))
      (if (mm-failp header)
          header
        (let ((result (cd7-proof-verify (a7-ip-pk ip) (a7-pc-bbs-proof pc) header ph values
                                        (a7-pc-commitments pc) (a7-schema-message-types schema)
                                        (a7-disclosure-states request k schema))))
          (cond ((eq result :abort) :abort)
                ((not (eq result :valid)) :invalid)
                (t (let ((more (a7-verify-bbs-proofs (+ 1 k) (cdr issuers) (cdr pcs) request
                                                     ph)))
                     (if (mm-failp more)
                         more
                       (cons (a7-pairs (a7-creq-disclose (nth k (a7-req-credentials request)))
                                       values)
                             more))))))))))

;; The plugin loop, from P over PES = request.plugins[p..], VIEWS = views[p..] and
;; PROOFS = plugin_proofs[p..]: the outputs, or a failure.
(defun a7-verify-plugin-proofs (p pes views proofs nonce env)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes)
      nil
    (let* ((pe (car pes))
           (env-context (a7-env-context nonce env p))
           (output (a7-plugin-verify (a7-pe-plugin-id pe) env-context (car views)
                                     (a7-pe-params pe) (car proofs))))
      (if (mm-failp output)
          output
        (let ((more (a7-verify-plugin-proofs (+ 1 p) (cdr pes) (cdr views) (cdr proofs)
                                             nonce env)))
          (if (mm-failp more)
              more
            (cons output more)))))))

(defun a7-verify-presentation (registry issuers request presentation)
  (let ((check (a7-verifier-check-request registry issuers request)))
    (if (mm-failp check)
        check
      (let ((parsed (a7-parse-presentation presentation issuers request)))
        (if (eq parsed :invalid)
            :invalid
          (let ((ph (a7-presentation-header request)))
            (if (mm-failp ph)
                ph
              (let ((disclosed (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request ph)))
                (if (mm-failp disclosed)
                    disclosed
                  (let ((statements (a7-verifier-statements issuers request parsed)))
                    (if (mm-failp statements)
                        statements
                      (let ((outputs (a7-verify-plugin-proofs
                                      0 (a7-req-plugins request) (nth 1 statements)
                                      (nth 1 parsed) (a7-req-nonce request)
                                      (nth 0 statements))))
                        (if (mm-failp outputs)
                            outputs
                          (list disclosed outputs))))))))))))))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers. They are not procedures of
;; the text: each names the hypotheses of a statement (EV-2' (f), DR-TOP).

;; Every schema of ISSUERS satisfies valid_schema (A.7.1.4). validate_request checks it
;; (ev-valid-schemas-of-validate-request, injective.lisp), so the statements with
;; validate_request VALID do not carry it.
(defun a7-valid-schemas (issuers)
  (if (endp issuers)
      t
    (and (a7-valid-schema (a7-ip-schema (car issuers)))
         (a7-valid-schemas (cdr issuers)))))

;; EV-2' (f): a verifier run whose results EV-2' compares: validate_request(request, issuers)
;; is VALID, and verifier_statements(issuers, request, parsed) succeeds (returns neither INVALID
;; nor ABORT), so its env is the result of Tr. (No conjunct "every schema of issuers is valid":
;; validate_request checks it.)
(defun ev-run-ok (issuers request parsed)
  (and (equal (a7-validate-request request issuers) :valid)
       (not (mm-failp (a7-verifier-statements issuers request parsed)))))

;; DR-TOP, hypothesis A3b (named; open point b) of A.9.5: the joint extraction of the
;; Fiat-Shamir proofs of one presentation). For plugin entry P of REQUEST,
;; (plugin_id, k, attribute, params) = request.plugins[p], with the values that
;; verify_presentation(issuers, request, presentation) computes:
;;  - two BBS proofs BBS1, BBS2 for credential k's inputs as verify_presentation passes them to
;;    ProofVerify (PK = issuers[k].pk, credential_header(issuers[k]), ph =
;;    presentation_header(request), the disclosed values and the commitments that
;;    parse_presentation returned for k, schema_message_types(schema),
;;    disclosure_states(request, k, schema)) that pass CD-10's hypotheses: ProofVerify's checks
;;    and pairing check without the challenge equation (cd10-checks-and-pairing), the same first
;;    message (cd10-init-res: A_bar, B_bar, D, T1, T2, domain, C_tildes), different challenges;
;;  - two range proofs RP1, RP2 for entry p's statement as DateRangeVerify (A.7.3.7.5) computes
;;    it from views[p] of verifier_statements: (lo, hi) = date_range_setup(view.attribute,
;;    params), D = view.commitments[0], C_prime = D - Y_0 * lo, n = hi - lo, that pass RP-4's
;;    hypotheses: every check of range_proof_verify except the challenge comparison
;;    (rp-checks-but-challenge), the same digit commitments, the same recomputed A_i and B_i
;;    (the first message), different challenges. (The challenge comparison is the only check of
;;    range_proof_verify that reads DateRangeVerify's binding; RP-4 (0).)
;; Nothing else: no extracted value and no property of one is assumed. The proofs need not be
;; the presentation's own; that the presentation is accepted, that entry p is a date-range entry
;; and that the schemas are valid are separate hypotheses of DR-TOP.
(defun a3b-transcript-pairs-p (issuers request presentation p bbs1 bbs2 rp1 rp2)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (pc (nth k (nth 0 parsed)))
         ;; ProofVerify's inputs for credential k (verify_presentation, A.7.1.12)
         (pk (a7-ip-pk ip))
         (header (a7-credential-header ip))
         (ph (a7-presentation-header request))
         (values (a7-pc-disclosed pc))
         (commitments (a7-pc-commitments pc))
         (types (a7-schema-message-types schema))
         (states (a7-disclosure-states request k schema))
         ;; DateRangeVerify's statement for entry p (A.7.3.7.5)
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (d (nth 0 (a7-cv-commitments view)))
         (gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
         (n (- hi lo))
         (kk (len (rp-range-bases n)))
         (t1 (rp-parse-proof rp1 kk))
         (t2 (rp-parse-proof rp2 kk)))
    (and
     ;; the BBS pair (CD-10's hypotheses)
     (cd10-checks-and-pairing pk bbs1 header ph values commitments types states)
     (cd10-checks-and-pairing pk bbs2 header ph values commitments types states)
     (equal (cd10-init-res pk bbs1 header values types states)
            (cd10-init-res pk bbs2 header values types states))
     (not (equal (nth 10 (octets-to-proof bbs1)) (nth 10 (octets-to-proof bbs2))))
     ;; the range pair (RP-4's hypotheses)
     (rp-checks-but-challenge c-prime n rp1)
     (rp-checks-but-challenge c-prime n rp2)
     (equal (nth 1 t1) (nth 1 t2))
     (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
            (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
     (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
            (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
     (not (equal (nth 0 t1) (nth 0 t2))))))

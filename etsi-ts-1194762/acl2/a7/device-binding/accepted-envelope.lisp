; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "accepted-trace")

;; Export the existing Annex verifier inputs and framing, with credential and
;; plugin positions kept distinct. The exported schema encoding is produced
;; from the selected issuer's configured schema.
(defun ep-verifier-envelope-data (issuers request parsed p)
  (let* ((pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (ip (nth k issuers))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip))
         (indexes (a7-message-indexes request k schema))
         (c-idx (nth 0 indexes))
         (d-idx (nth 1 indexes))
         (scalars (a7-disclosed-scalars ip d-idx (a7-pc-disclosed pc)))
         (inputs (ep-retained-device-inputs issuers request parsed p)))
    (list (cons :plugin-index p)
          (cons :credential-index k)
          (cons :nonce (a7-req-nonce request))
          (cons :request-audience (a7-req-audience request))
          (cons :request-body (a7-encode-request-body request))
          (cons :request-context (a7-request-context request))
          (cons :envelope (nth 0 (a7-verifier-statements issuers request parsed)))
          (cons :credential-statements (a7-verifier-cstmts 0 issuers (nth 0 parsed) request))
          (cons :credential-fields (ev-cstmt-fields ip d-idx scalars c-idx (a7-pc-commitments pc)))
          (cons :issuer-pk (a7-ip-pk ip))
          (cons :encoded-schema (a7-encode-schema schema))
          (cons :credential-header (a7-credential-header ip))
          (cons :disclosed-octets (a7-disclosed-octets d-idx scalars))
          (cons :disclosed-indexes d-idx)
          (cons :disclosed-scalars scalars)
          (cons :committed-indexes c-idx)
          (cons :bbs-proof (a7-pc-bbs-proof pc))
          (cons :device-proof (nth p (nth 1 parsed)))
          (cons :logical-key (ep-logical-device-address (nth 2 inputs) (nth 0 inputs))))))

(defun ep-accepted-device-envelope-data (registry issuers request presentation p)
  (let ((pes (a7-req-plugins request)))
    (if (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
             (natp p) (< p (len pes))
             (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*))
        (ep-verifier-envelope-data issuers request
                                   (a7-parse-presentation presentation issuers request) p)
      :invalid)))

(local
 (in-theory (disable ep-verify-presentation a7-parse-presentation a7-verifier-statements
                     a7-verifier-cstmts a7-request-context a7-envelope-statement
                     a7-verify-bbs-proofs a7-credential-statement a7-credential-header
                     ev-env-is-tr ev-cstmt-is-tr ev-header-is-tr ev-cstmt-fields
                     a7-disclosure-states a7-message-indexes a7-disclosed-scalars
                     a7-disclosed-octets a7-encode-schema cd7-proof-verify a7-tr
                     ep-retained-device-inputs ep-logical-device-address)))

(local
 (defthm ep-accepted-credential-index-bound
   (let* ((pes (a7-req-plugins request))
          (pe (nth p pes))
          (k (a7-pe-credential pe)))
     (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                   (natp p) (< p (len pes)))
              (< k (len issuers))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-presentation-acceptance ev-validate-facts
                  (:instance ev-member-nth (l (a7-req-plugins request)))
                  (:instance ev-entry-names-of-member (pe (nth p (a7-req-plugins request)))
                             (pes (a7-req-plugins request)))
                  (:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil)
                             (k (a7-pe-credential (nth p (a7-req-plugins request))))
                             (name (a7-pe-attribute (nth p (a7-req-plugins request))))))
            :in-theory (theory 'minimal-theory)))))

;; The verifier's successful statement construction fixes both complete Tr
;; frames and the selected credential in request order.
(defthm ep-verifier-envelope-data-framing
  (let* ((data (ep-verifier-envelope-data issuers request parsed p))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ctx (cdr (assoc-equal :request-context data)))
         (env (cdr (assoc-equal :envelope data)))
         (cstmts (cdr (assoc-equal :credential-statements data)))
         (fields (cdr (assoc-equal :credential-fields data)))
         (cstmt (nth k cstmts)))
    (implies (and (not (mm-failp (a7-verifier-statements issuers request parsed)))
                  (natp k) (< k (len issuers)))
             (and (equal (len cstmts) (len issuers))
                  (equal env (a7-envelope-statement ctx cstmts))
                  (true-listp env)
                  (equal (ev-parse-tr env)
                         (list *a7-dst-env* (ev-normal-fields (ev-env-fields ctx cstmts))))
                  (equal cstmt (a7-tr *a7-dst-cstmt* fields))
                  (equal (ev-parse-tr cstmt)
                         (list *a7-dst-cstmt* (ev-normal-fields fields))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ev-verifier-statements-parts (iss issuers) (req request))
                 (:instance ev-nth-verifier-cstmts-not-fail
                            (j 0) (k (a7-pe-credential (nth p (a7-req-plugins request))))
                            (pcs (nth 0 parsed)))
                 (:instance ev-parse-tr-of-tr (dst *a7-dst-env*)
                            (fields (ev-env-fields (a7-request-context request)
                                      (a7-verifier-cstmts 0 issuers (nth 0 parsed) request))))
                 (:instance ev-true-listp-of-tr (dst *a7-dst-env*)
                            (fields (ev-env-fields (a7-request-context request)
                                      (a7-verifier-cstmts 0 issuers (nth 0 parsed) request)))))
           :in-theory (union-theories
                       (theory 'ground-zero)
                       '(ep-verifier-envelope-data assoc-equal car-cons cdr-cons
                         ev-len-verifier-cstmts ev-nth-verifier-cstmts
                         ev-env-is-tr ev-cstmt-is-tr
                         ev-parse-tr-of-tr ev-true-listp-of-tr
                         (:executable-counterpart true-list-fix) (:executable-counterpart binary-+))))))

;; The logical root's original message holds exactly the exported envelope.
;; Tr reads the request nonce as a proper list, which is the original nonce
;; whenever the verifier's supplied nonce is an octet string.
(defthm ep-accepted-device-envelope-data-message
  (let* ((data (ep-accepted-device-envelope-data registry issuers request presentation p))
         (key (cdr (assoc-equal :logical-key data)))
         (scope (ep-decode-logical-message (nth 0 key)))
         (pes (a7-req-plugins request))
         (pe (nth p pes)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (not (eq data :invalid))
                  (equal key (ep-accepted-device-logical-key registry issuers request presentation p))
                  (equal (cdr (assoc-equal :nonce data)) (a7-req-nonce request))
                  (equal (nth 6 scope) (true-list-fix (cdr (assoc-equal :nonce data))))
                  (equal (nth 4 scope) (cdr (assoc-equal :envelope data))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-accepted-device-inputs-from-bytes
                 (:instance ev-verifier-statements-parts
                            (iss issuers) (req request)
                            (parsed (a7-parse-presentation presentation issuers request)))
                 (:instance ep-decode-logical-message-reads-fields
                            (ec (a7-env-context (a7-req-nonce request)
                                                 (nth 0 (a7-verifier-statements issuers request
                                                         (a7-parse-presentation presentation issuers request))) p))
                            (view (nth p (nth 1 (a7-verifier-statements issuers request
                                                       (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (pr (nth 0 (ep-retained-device-inputs issuers request
                                           (a7-parse-presentation presentation issuers request) p)))))
           :in-theory (union-theories
                       (theory 'ground-zero)
                       '(ep-accepted-device-envelope-data ep-verifier-envelope-data assoc-equal
                         ep-accepted-device-logical-key ep-retained-device-inputs
                         ep-logical-device-address a7-env-context a7-ec-env a7-ec-nonce
                         a7-ec-plugin-index ev-env-is-tr ev-true-listp-of-tr
                         ev-true-list-fix-when-true-listp nth nth-0-cons nth-add1
                         car-cons cdr-cons (:executable-counterpart binary-+))))))

;; The BBS proof that passed the verifier used the exported issuer key,
;; independently constructed credential header and the parsed disclosures.
;; The encoded disclosure vector in the selected frame uses those same values.
(defthm ep-accepted-device-envelope-data-bbs
  (let* ((data (ep-accepted-device-envelope-data registry issuers request presentation p))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (k (a7-pe-credential pe))
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (parsed (a7-parse-presentation presentation issuers request))
         (pc (nth k (nth 0 parsed)))
         (cstmts (cdr (assoc-equal :credential-statements data)))
         (fields (cdr (assoc-equal :credential-fields data)))
         (cstmt (nth k cstmts)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes)) (natp k)
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (< k (len cstmts))
                  (equal (cdr (assoc-equal :credential-index data)) k)
                  (equal (cdr (assoc-equal :encoded-schema data)) (a7-encode-schema schema))
                  (equal (cdr (assoc-equal :disclosed-octets data))
                         (a7-disclosed-octets (cdr (assoc-equal :disclosed-indexes data))
                                              (cdr (assoc-equal :disclosed-scalars data))))
                  (equal (ev-parse-tr cstmt)
                         (list *a7-dst-cstmt* (ev-normal-fields fields)))
                  (equal (cd7-proof-verify (cdr (assoc-equal :issuer-pk data))
                                           (cdr (assoc-equal :bbs-proof data))
                                           (cdr (assoc-equal :credential-header data))
                                           (a7-presentation-header request)
                                           (a7-pc-disclosed pc) (a7-pc-commitments pc)
                                           (a7-schema-message-types schema)
                                           (a7-disclosure-states request k schema))
                         :valid))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-accepted-credential-index-bound
                 (:instance ep-verifier-envelope-data-framing
                            (parsed (a7-parse-presentation presentation issuers request)))
                 (:instance sock-verify-bbs-proofs-nth (i (a7-pe-credential
                                                          (nth p (a7-req-plugins request))))
                            (k 0) (iss issuers)
                            (pcs (nth 0 (a7-parse-presentation presentation issuers request)))
                            (ph (a7-presentation-header request))))
           :in-theory (union-theories
                       (theory 'ground-zero)
                       '(ep-accepted-device-envelope-data ep-verifier-envelope-data assoc-equal
                         car-cons cdr-cons (:executable-counterpart binary-+))))))

;; ProofVerify and the credential statement choose identical signed disclosure
;; positions and map the identical raw disclosed values with that schema.
(defthm ep-accepted-device-envelope-data-disclosures
  (let* ((data (ep-accepted-device-envelope-data registry issuers request presentation p))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (types (a7-schema-message-types schema))
         (states (a7-disclosure-states request k schema))
         (parsed (a7-parse-presentation presentation issuers request))
         (pc (nth k (nth 0 parsed)))
         (d-idx (cdr (assoc-equal :disclosed-indexes data)))
         (c-idx (cdr (assoc-equal :committed-indexes data))))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes)) (natp k)
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (a7-valid-schema schema)
                  (equal (mm-disclosure-indexes states (len types)) (list d-idx c-idx))
                  (mm-valid-indexes-loop d-idx (len types))
                  (equal (cdr (assoc-equal :disclosed-scalars data))
                         (mm-messages-to-scalars (a7-pc-disclosed pc)
                                                (mm-select types d-idx) *mm-api-id*)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-accepted-credential-index-bound
                 ev-valid-schemas-of-validate-request
                 (:instance ev-valid-schemas-nth-any
                            (k (a7-pe-credential (nth p (a7-req-plugins request)))))
                 (:instance ev-3-indexes-valid
                            (k (a7-pe-credential (nth p (a7-req-plugins request))))
                            (schema (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))))
                 (:instance ev-3-indexes-are-disclosure-indexes
                            (k (a7-pe-credential (nth p (a7-req-plugins request))))
                            (schema (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers)))))
           :in-theory (union-theories
                       (theory 'ground-zero)
                       '(ep-accepted-device-envelope-data ep-verifier-envelope-data assoc-equal
                         a7-disclosed-scalars car-cons cdr-cons)))))

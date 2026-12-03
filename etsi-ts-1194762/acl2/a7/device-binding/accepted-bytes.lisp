; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "core-openings")
(include-book "logical-address")

(local
 (defthm ep-message-representative-requires-message
   (implies (not (mm-failp (ep-device-proof-inputs ec view params proof bits)))
            (not (mm-failp (nth 2 (ep-device-proof-inputs ec view params proof bits)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                                              '(ep-device-proof-inputs
                                                ep-device-message-representative a7-sha256
                                                mm-failp))))))

(local
 (defthm ep-signed-message-nonce-field
   (let ((msg (ep-device-message stmt nonce nh)))
     (implies (not (mm-failp msg))
              (equal (nth 1 (a7-field-values (cadr (ev-parse-tr msg))))
                     (true-list-fix nonce))))
   :rule-classes nil
   :hints (("Goal"
            :use (:instance ev-parse-tr-of-tr (dst *ep-dst-device-message*)
                            (fields (list (list (mm-ascii "statement") stmt)
                                          (list (mm-ascii "nv") nonce)
                                          (list (mm-ascii "nh") nh))))
            :in-theory (union-theories (theory 'ground-zero)
                                       '(ep-device-message ev-normal-fields a7-field-values
                                         (:executable-counterpart mm-ascii)))))))

(local
 (defthm ep-accepted-body-byte-fields
   (let* ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
          (inputs (ep-device-proof-inputs ec view params proof bits))
          (decoded (nth 1 inputs))
          (pr (nth 0 inputs))
          (msg (nth 2 inputs)))
     (implies (ep-proof-body-accepted ec view params proof)
              (and (not (mm-failp inputs))
                   (not (equal pr :invalid))
                   (equal decoded (ep-decode-params params))
                   (equal pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded)
                                                      (nth 3 decoded) (nth 4 decoded)))
                   (equal msg (ep-device-message-from-proof ec view params pr))
                   (not (mm-failp msg))
                   (equal (nth 1 (a7-field-values (cadr (ev-parse-tr msg))))
                          (true-list-fix (a7-ec-nonce ec)))
                   (equal (nth 3 inputs) (ep-device-message-representative msg))
                   (equal (nth 6 inputs) (ep-proof-binding-digest msg pr)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-device-proof-body-checks
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
                  (:instance ep-device-proof-inputs-bound-message
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
                  (:instance ep-message-representative-requires-message
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
                  (:instance ep-signed-message-nonce-field
                             (stmt (ep-plugin-statement
                                    ec (a7-attr-name (a7-cv-attribute view)) params
                                    (ep-pr-t-oct (nth 0 (ep-device-proof-inputs
                                                         ec view params proof
                                                         (ep-ecdsa-pop-check-request
                                                          (a7-cv-attribute view) params))))))
                             (nonce (a7-ec-nonce ec))
                             (nh (ep-pr-nh (nth 0 (ep-device-proof-inputs
                                                   ec view params proof
                                                   (ep-ecdsa-pop-check-request
                                                    (a7-cv-attribute view) params)))))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ep-proof-body-accepted ep-device-message-from-proof))))))

;; The nonce comes from the supplied verifier request; the plugin proof and its
;; EPH fields come from the accepted presentation. The message here is the
;; actual one used to compute the ECDSA representative and binding digest.
(defthm ep-accepted-device-inputs-from-bytes
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (nonce (a7-req-nonce request))
         (ec (a7-env-context nonce (nth 0 statements) p))
         (view (nth p (nth 1 statements)))
         (proof (nth p (nth 1 parsed)))
         (params (a7-pe-params pe))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
         (inputs (ep-device-proof-inputs ec view params proof bits))
         (decoded (nth 1 inputs))
         (pr (nth 0 inputs))
         (msg (nth 2 inputs)))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (not (equal parsed :invalid))
                  (not (mm-failp inputs))
                  (not (equal pr :invalid))
                  (equal decoded (ep-decode-params params))
                  (equal pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded)
                                                     (nth 3 decoded) (nth 4 decoded)))
                  (equal msg (ep-device-message-from-proof ec view params pr))
                  (not (mm-failp msg))
                  (equal (nth 1 (a7-field-values (cadr (ev-parse-tr msg))))
                         (true-list-fix nonce))
                  (implies (true-listp nonce)
                           (equal (nth 1 (a7-field-values (cadr (ev-parse-tr msg)))) nonce))
                  (equal (nth 3 inputs) (ep-device-message-representative msg))
                  (equal (nth 6 inputs) (ep-proof-binding-digest msg pr)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-presentation-device-output
                 (:instance ep-accepted-body-byte-fields
                            (ec (a7-env-context (a7-req-nonce request)
                                                 (nth 0 (a7-verifier-statements
                                                         issuers request
                                                         (a7-parse-presentation presentation issuers request))) p))
                            (view (nth p (nth 1 (a7-verifier-statements
                                                 issuers request
                                                 (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(a7-ec-nonce a7-env-context nth-0-cons
                                        ev-true-list-fix-when-true-listp)))))

;; The ordered limb reads the commitment from the accepted BBS proof, through
;; the same original signed-message index used by BBS ProofVerify.
(defthm ep-accepted-device-signed-index
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (found (a7-find-attribute schema (a7-pe-attribute pe)))
         (idx (a7-found-idx found))
         (states (a7-disclosure-states request k schema))
         (bbs-indexes (cadr (mm-disclosure-indexes states (len states))))
         (parsed (a7-parse-presentation presentation issuers request))
         (pc (nth k (nth 0 parsed)))
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (i (nth j idx))
         (b (cd7-position bbs-indexes i)))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)
                  (natp j) (< j (len idx)))
             (and (not (eq found :none))
                  (equal (a7-cv-credential view) k)
                  (equal (a7-cv-indexes view) idx)
                  (equal i (+ (car idx) j))
                  (< b (len bbs-indexes))
                  (equal (nth b bbs-indexes) i)
                  (equal (nth j (a7-cv-commitments view))
                         (nth b (a7-pc-commitments pc))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-device-presentation-view
                 ep-device-presentation-coordinate-wiring ep-device-bbs-indexes-aligned)
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(a7-cv-credential a7-cv-indexes nth-0-cons nth-add1
                                        car-cons cdr-cons (:e binary-+))))))

(local
 (defun ep-parse-credential-index-induction (k issuers request rest j)
   (declare (xargs :measure (acl2-count issuers)
                   :hints (("Goal" :in-theory (theory 'ground-zero)))))
   (if (or (endp issuers) (zp j))
       (list k issuers request rest j)
     (mv-let (n-d rest1)
       (a7-read-u16 rest)
       (let ((disc (a7-parse-disclosed n-d rest1)))
         (mv-let (bbs rest2)
           (a7-read-var32 *a7-max-bbs-proof* (cadr disc))
           (declare (ignore bbs))
           (ep-parse-credential-index-induction (+ 1 k) (cdr issuers) request
                                                 rest2 (- j 1))))))))

(local
 (defthm ep-parse-credential-bbs-points
   (let* ((creds (a7-parse-credentials k issuers request rest))
          (pc (nth j (car creds)))
          (proof (octets-to-proof (a7-pc-bbs-proof pc))))
     (implies (and (not (eq creds :invalid)) (natp k) (natp j) (< j (len issuers)))
              (and (not (eq proof :invalid))
                   (equal (a7-pc-commitments pc) (nth 8 proof))
                   (equal (nth 7 proof) (len (nth 0 (a7-message-indexes
                                                       request (+ k j)
                                                       (a7-ip-schema (nth j issuers)))))))))
   :rule-classes nil
   :hints (("Goal"
            :induct (ep-parse-credential-index-induction k issuers request rest j)
            :expand ((a7-parse-credentials k issuers request rest))
            :in-theory (union-theories (theory 'ground-zero)
                                       '(a7-parse-credentials a7-pc-bbs-proof a7-pc-commitments
                                         (:induction ep-parse-credential-index-induction) nth len))))))

(local
 (defthm ep-presentation-bbs-points
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pc (nth k (nth 0 parsed)))
          (proof (octets-to-proof (a7-pc-bbs-proof pc))))
     (implies (and (not (eq parsed :invalid)) (natp k) (< k (len issuers)))
              (and (not (eq proof :invalid))
                   (equal (a7-pc-commitments pc) (nth 8 proof))
                   (equal (nth 7 proof) (len (nth 0 (a7-message-indexes
                                                       request k
                                                       (a7-ip-schema (nth k issuers)))))))))
   :rule-classes nil
   :hints (("Goal"
            :use (:instance ep-parse-credential-bbs-points
                            (k 0) (j k)
                            (rest (mv-nth 1 (a7-read-u8 (mv-nth 1 (a7-read 5 presentation))))))
            :in-theory (union-theories (theory 'ground-zero) '(a7-parse-presentation))))))

;; The commitments are from the points embedded in the parsed BBS proof
;; octets. Its declared count is the size of the verifier's committed index
;; vector, so the coordinate selector is in range on the point vector too.
(defthm ep-accepted-device-bbs-commitments-from-bytes
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (states (a7-disclosure-states request k schema))
         (indexes (cadr (mm-disclosure-indexes states (len states))))
         (parsed (a7-parse-presentation presentation issuers request))
         (pc (nth k (nth 0 parsed)))
         (bbs (octets-to-proof (a7-pc-bbs-proof pc))))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)
                  (natp k))
             (and (not (eq bbs :invalid))
                  (equal (a7-pc-commitments pc) (nth 8 bbs))
                  (equal (len (a7-pc-commitments pc)) (len indexes)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-device-bbs-indexes-aligned ev-validate-facts
                 (:instance ev-member-nth (l (a7-req-plugins request)))
                 (:instance ev-entry-names-of-member (pe (nth p (a7-req-plugins request)))
                            (pes (a7-req-plugins request)))
                 (:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil)
                            (k (a7-pe-credential (nth p (a7-req-plugins request))))
                            (name (a7-pe-attribute (nth p (a7-req-plugins request)))))
                 (:instance ep-presentation-bbs-points
                            (k (a7-pe-credential (nth p (a7-req-plugins request)))))
                 (:instance cd5-decode-valid
                            (s (a7-pc-bbs-proof
                                (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                     (nth 0 (a7-parse-presentation presentation issuers request)))))))
           :in-theory (union-theories (theory 'ground-zero)
                                      '((:forward-chaining cd7-valid-proof-tuple-facts))))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "accepted-envelope")

;; The socket projection keeps the original request, presentation and issuer
;; list for parsing and transcript construction. It verifies the BBS proof
;; for the selected device credential and the device proof at position P.
(defun ep-verify-socket-presentation (registry issuers request presentation p)
  (let ((pes (a7-req-plugins request)))
    (if (or (not (natp p)) (>= p (len pes)))
        :invalid
      (let* ((pe (nth p pes))
             (k (a7-pe-credential pe)))
        (if (and (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)
                 (member-equal *a7-plugin-id-device-binding* registry)
                 (equal (a7-validate-request request issuers) :valid)
                 (natp k) (< k (len issuers)))
            (let ((parsed (a7-parse-presentation presentation issuers request))
                  (ph (a7-presentation-header request)))
              (if (or (eq parsed :invalid) (mm-failp ph))
                  :invalid
                (let* ((bbs (a7-verify-bbs-proofs
                             k (list (nth k issuers)) (list (nth k (nth 0 parsed))) request ph))
                       (statements (a7-verifier-statements issuers request parsed)))
                  (if (and (not (mm-failp bbs))
                           (not (mm-failp statements))
                           (equal (ep-device-verify
                                   (a7-env-context (a7-req-nonce request) (nth 0 statements) p)
                                   (nth p (nth 1 statements))
                                   (a7-pe-params pe)
                                   (nth p (nth 1 parsed)))
                                  nil))
                      (ep-verifier-envelope-data issuers request parsed p)
                    :invalid))))
          :invalid)))))

(local
 (in-theory (disable ep-verify-presentation ep-envelope-check-entries
                     ep-envelope-check-request ep-verify-socket-presentation
                     a7-validate-request a7-parse-presentation a7-presentation-header
                     a7-verifier-statements a7-verify-bbs-proofs
                     a7-credential-header cd7-proof-verify ep-envelope-verify-entries
                     ep-device-verify ep-ecdsa-pop-check-request ep-limbs-per-coordinate
                     ep-proof-body-accepted ep-verifier-envelope-data
                     ep-accepted-device-envelope-data a7-env-context
                     a7-req-plugins a7-req-nonce a7-pe-credential a7-pe-plugin-id a7-pe-params
                     mm-failp)))

(local
 (defthm ep-full-verifier-registered-header
   (implies (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
            (and (not (mm-failp (ep-envelope-check-entries registry issuers
                                                           (a7-req-plugins request))))
                 (not (mm-failp (a7-presentation-header request)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable ep-verify-presentation mm-failp)))))

(local
 (defthm ep-registered-entry-of-checked-entries
   (implies (and (not (mm-failp (ep-envelope-check-entries registry issuers pes)))
                 (natp p) (< p (len pes)))
            (member-equal (a7-pe-plugin-id (nth p pes)) registry))
   :rule-classes nil
   :hints (("Goal" :induct (nth p pes)
            :in-theory (enable ep-envelope-check-entries mm-failp)))))

(local
 (defthm ep-encoded-entry-has-natural-credential
   (implies (and (not (mm-failp (a7-encode-plugin-entries pes)))
                 (natp p) (< p (len pes)))
            (natp (a7-pe-credential (nth p pes))))
   :rule-classes nil
   :hints (("Goal" :induct (nth p pes)
            :in-theory (e/d (a7-encode-plugin-entries a7-u8)
                            (a7-cat-list a7-fail-in a7-uint))))))

(local
 (defthm ep-framed-entry-has-natural-credential
   (implies (and (not (mm-failp (a7-presentation-header request)))
                 (natp p) (< p (len (a7-req-plugins request))))
            (natp (a7-pe-credential (nth p (a7-req-plugins request)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-encoded-entry-has-natural-credential
                             (pes (a7-req-plugins request)))
                  (:instance ev-fail-in-when-tr-not-fail
                             (dst *a7-dst-ph*)
                             (fields (list (list (mm-ascii "nv") (a7-req-nonce request))
                                           (list (mm-ascii "ctx") (a7-request-context request)))))
                  (:instance ev-fail-in-when-tr-not-fail
                             (dst *a7-dst-ctx*)
                             (fields (list (list (mm-ascii "protocol") *a7-framework-id*)
                                           (list (mm-ascii "audience") (a7-req-audience request))
                                           (list (mm-ascii "body") (a7-encode-request-body request))))))
            :in-theory (union-theories
                        (theory 'minimal-theory)
                        '(a7-presentation-header a7-request-context a7-encode-request-body
                          a7-field-values ev-failp-of-cat-list ev-fail-in-of-cons ev-fail-in-of-nil
                          car-cons cdr-cons (:e endp) (:e a7-field-values) (:e mm-ascii)))))))

(local
 (defthm ep-validated-entry-credential-bound
   (implies (and (equal (a7-validate-request request issuers) :valid)
                 (natp p) (< p (len (a7-req-plugins request))))
            (< (a7-pe-credential (nth p (a7-req-plugins request))) (len issuers)))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-validate-facts
                  (:instance ev-member-nth (l (a7-req-plugins request)))
                  (:instance ev-entry-names-of-member (pe (nth p (a7-req-plugins request)))
                             (pes (a7-req-plugins request)))
                  (:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil)
                             (k (a7-pe-credential (nth p (a7-req-plugins request))))
                             (name (a7-pe-attribute (nth p (a7-req-plugins request))))))
            :in-theory (theory 'minimal-theory)))))

(local
 (defun ep-bbs-selection-induct (i k issuers pcs)
   (if (or (zp i) (endp issuers))
       (list i k issuers pcs)
     (ep-bbs-selection-induct (1- i) (1+ k) (cdr issuers) (cdr pcs)))))

(local
 (defthm ep-accepted-bbs-selection
   (implies (and (not (mm-failp (a7-verify-bbs-proofs k issuers pcs request ph)))
                 (natp k) (natp i) (< i (len issuers)))
            (not (mm-failp (a7-verify-bbs-proofs
                            (+ k i) (list (nth i issuers)) (list (nth i pcs)) request ph))))
   :rule-classes nil
   :hints (("Goal" :induct (ep-bbs-selection-induct i k issuers pcs)
            :in-theory (union-theories
                        (theory 'ground-zero)
                        '((:induction ep-bbs-selection-induct) a7-verify-bbs-proofs mm-failp nth len natp
                          car-cons cdr-cons (:e endp) (:e a7-verify-bbs-proofs)
                          acl2::fold-consts-in-+ acl2::associativity-of-+
                          acl2::commutativity-of-+ acl2::unicity-of-0))))))

;; Joint acceptance suffices for socket acceptance at every selected device
;; entry. The result is the same accepted input record, including the original
;; nonce, issuer, BBS proof, designated device proof and device logical key.
(defthm ep-verify-socket-presentation-of-full-acceptance
  (let* ((pes (a7-req-plugins request))
         (pe (nth p pes))
         (socket (ep-verify-socket-presentation registry issuers request presentation p)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (not (mm-failp socket))
                  (equal socket
                         (ep-accepted-device-envelope-data registry issuers request presentation p)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-presentation-device-output
                 ep-full-verifier-registered-header ep-framed-entry-has-natural-credential
                 ep-validated-entry-credential-bound
                 (:instance ep-registered-entry-of-checked-entries (pes (a7-req-plugins request)))
                 (:instance ep-accepted-bbs-selection
                            (k 0) (i (a7-pe-credential (nth p (a7-req-plugins request))))
                            (pcs (nth 0 (a7-parse-presentation presentation issuers request)))
                            (ph (a7-presentation-header request)))
                 (:instance ep-device-verify-acceptance
                            (ec (a7-env-context (a7-req-nonce request)
                                                (nth 0 (a7-verifier-statements
                                                        issuers request
                                                        (a7-parse-presentation presentation issuers request)))
                                                p))
                            (view (nth p (nth 1 (a7-verifier-statements
                                                  issuers request
                                                  (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(ep-verify-socket-presentation ep-accepted-device-envelope-data
                         ev-failp-when-consp (:type-prescription ep-verifier-envelope-data)
                         (:e binary-+) (:e integerp) natp acl2::fix (:e <)
                         (:rewrite acl2::commutativity-of-+)
                         (:rewrite acl2::unicity-of-0))))))

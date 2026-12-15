; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-common-evidence")

;; Constructor paired with PublicFields.emit. Unused parsed components
;; are kept in the source record. No cryptographic test is changed.
(defun ep-ordinary-rows (target presentation nonce context k p credentials proofs
                        envelope bbs eph sha-cells shake-cells)
  (list (cons :target target) (cons :presentation presentation)
        (cons :nonce nonce) (cons :context context)
        (cons :credential-index k) (cons :plugin-index p)
        (cons :credentials credentials) (cons :plugin-proofs proofs)
        (cons :envelope envelope) (cons :bbs bbs) (cons :eph eph)
        (cons :sha-cells sha-cells) (cons :shake-cells shake-cells)))

(defthm ep-ordinary-rows-actual
  (let* ((result (ep-public-full-reader sha shake registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (entry (nth p (a7-req-plugins request)))
         (device (ep-prepare-public-device-operands sha shake issuers request presentation p))
         (support (ep-public-full-reader-support sha shake issuers request presentation p)))
    (equal (ep-public-accepted-fields sha shake registry issuers request presentation p)
           (if (consp result)
               (ep-ordinary-rows
                (car result) presentation (a7-req-nonce request) (a7-request-context request)
                (a7-pe-credential entry) p (nth 0 parsed) (nth 1 parsed) (nth 0 device)
                (ep-public-selected-bbs-fields sha issuers request presentation p)
                (ep-public-selected-eph-fields sha shake request p parsed device)
                (ep-retain-read-cells (car support) sha)
                (ep-retain-read-cells (cadr support) shake))
             :invalid)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                    '(ep-ordinary-rows ep-public-accepted-fields)))))

(defthm ep-ordinary-rows-bbs
  (let ((record (ep-ordinary-rows target presentation nonce context k p credentials proofs
                                   envelope bbs eph sha-cells shake-cells)))
    (and (equal (ep-accepted-field :bbs record) bbs)
         (equal (ep-accepted-field :eph record) eph)
         (equal (ep-accepted-field :signed-indexes (ep-accepted-bbs-wire-fields record))
                (nth 2 (ep-accepted-field :view eph)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                    '(ep-ordinary-rows ep-accepted-field ep-accepted-bbs-wire-fields
                      a7-cv-indexes (:definition assoc-equal) consp car-cons cdr-cons
                      (:executable-counterpart equal))))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-concrete-public-verifier")
(include-book "socket-public-staged-eph")

;; Start from the complete Annex verifier and one issued registry. The
;; registry identifies the A.7.2 device procedure; all other vetoes run.
;; Model the concrete primitive calls by their replies on the reached
;; addresses. The event uses an exact message and the ORIGINAL signing log.
(defthm ep-staged-unsigned-full-annex-acceptance
  (let* ((stage (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))
         (message (car (ep-socket-read-target registry issuers request presentation p))))
    (implies (and (ep-concrete-a7-dispatch-agrees registry issuers request presentation)
                  (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation))
             (iff (and (ep-staged-unsigned-message-p stage signing-log)
                       (equal (ep-accepted-field :target stage) target))
                  (and (ep-public-device-slot-registered-p issuers request p)
                       (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                       (equal target message)
                       (not (assoc-equal target signing-log))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-staged-full-verifier-target-iff ep-public-full-reader-at-concrete-a7)
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-staged-unsigned-message-p car-cons consp (:executable-counterpart equal))))))

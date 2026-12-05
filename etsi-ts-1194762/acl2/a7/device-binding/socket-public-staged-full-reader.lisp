; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-credential-machine")
(include-book "socket-public-staged-rows")

;; Start from an empty cache. Complete the credential reads before building
;; the envelope and asking for any dependent device address. Duplicate keys
;; on different stages see the same first matching public reply.
(defun ep-acquire-full-verifier-tables (sha shake issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (ph (a7-presentation-header request))
         (cache (ep-source-drive-credentials nil sha issuers request parsed ph)))
    (ep-staged-verifier-tables cache sha shake issuers request presentation p)))

(defthm ep-acquired-full-verifier-tables-agree
  (let ((tables (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
    (ep-read-support-agrees-p (ep-public-full-reader-support sha shake issuers request presentation p)
                               sha shake (car tables) (cadr tables)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-source-drive-credentials-ready
                   (cache nil) (parsed (a7-parse-presentation presentation issuers request))
                   (ph (a7-presentation-header request)))
                 (:instance ep-staged-verifier-tables-agree
                   (cache (ep-source-drive-credentials nil sha issuers request
                             (a7-parse-presentation presentation issuers request) (a7-presentation-header request)))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-acquire-full-verifier-tables ep-credential-phase-ready
                           ep-source-snapshot-consistent-p (:executable-counterpart equal))))))

;; Skip even the parser when the selected device slot is unregistered, just
;; as in the original full reader. An admitted slot still runs every veto.
(defun ep-staged-full-verifier-fields (sha shake registry issuers request presentation p)
  (if (not (ep-public-device-slot-registered-p issuers request p))
      :invalid
    (let ((tables (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
      (ep-public-accepted-fields (car tables) (cadr tables) registry issuers request presentation p))))

(defthm ep-staged-full-verifier-exact-result
  (equal (ep-accepted-fields-result (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))
         (ep-public-full-reader sha shake registry issuers request presentation p))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-acquired-full-verifier-tables-agree
                 (:instance ep-public-full-reader-on-agreeing-cells
                   (other-sha (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
                   (other-shake (cadr (ep-acquire-full-verifier-tables sha shake issuers request presentation p))))
                 (:instance ep-public-accepted-fields-result
                   (sha (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
                   (shake (cadr (ep-acquire-full-verifier-tables sha shake issuers request presentation p))))
                 ep-public-full-reader-result)
           :in-theory (union-theories (theory 'minimal-theory)
                       '(ep-staged-full-verifier-fields (:executable-counterpart ep-accepted-fields-result))))))

(defthm ep-staged-full-verifier-target-iff
  (let ((out (ep-staged-full-verifier-fields sha shake registry issuers request presentation p)))
    (iff (and (consp out) (equal (ep-accepted-field :target out) target))
         (equal (ep-public-full-reader sha shake registry issuers request presentation p) (list target))))
  :rule-classes nil
  :hints (("Goal" :use ep-staged-full-verifier-exact-result
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-accepted-fields-result car-cons (:executable-counterpart equal))))))

;; A signing-log entry is keyed by the exact message on which the device
;; returned a signature. Only the original execution's log is inspected.
(defun ep-staged-unsigned-message-p (record signing-log)
  (and (consp record)
       (not (assoc-equal (ep-accepted-field :target record) signing-log))))

(defthm ep-staged-full-verifier-unsigned-acceptance
  (let* ((record (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))
         (message (nth 2 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
    (iff (ep-staged-unsigned-message-p record signing-log)
         (and (ep-public-device-slot-registered-p issuers request p)
              (ep-public-presentation-accepts sha shake registry issuers request presentation)
              (not (assoc-equal message signing-log)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-staged-full-verifier-target-iff
                   (target (ep-accepted-field :target
                              (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))))
                 (:instance ep-staged-full-verifier-target-iff
                   (target (nth 2 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
                 (:instance ep-public-full-reader-target-iff
                   (target (ep-accepted-field :target
                              (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))))
                 (:instance ep-public-full-reader-target-iff
                   (target (nth 2 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))))
           :in-theory (union-theories (theory 'minimal-theory) '(ep-staged-unsigned-message-p)))))

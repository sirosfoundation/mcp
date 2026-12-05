; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-device-machine")
(include-book "socket-public-accepted-fields")

;; These are the three classes of credential reads required by the
;; original full-reader support. The second stage starts at the same
;; request and wire, using the credential-stage cache for the envelope.
(defun ep-credential-phase-ready (cache sha issuers request presentation)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (ph (a7-presentation-header request)))
    (and (ep-source-snapshot-consistent-p cache sha)
         (ep-read-cells-agree-p (ep-request-schema-keys (a7-req-credentials request) issuers) sha cache)
         (ep-read-cells-agree-p (ep-public-all-bbs-keys sha issuers request parsed ph (len issuers)) sha cache)
         (ep-read-cells-agree-p (ep-public-disclosure-keys sha 0 issuers (nth 0 parsed) request) sha cache))))

(defun ep-staged-plugin-reads (cache sha shake issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (statements (ep-public-verifier-statements cache issuers request parsed)))
    (ep-append-read-support
     (ep-drive-all-plugin-keys sha shake request parsed statements (len (a7-req-plugins request)))
     (ep-drive-plugin-keys sha shake request parsed statements p))))

(defun ep-staged-verifier-tables (cache sha shake issuers request presentation p)
  (let ((reads (ep-staged-plugin-reads cache sha shake issuers request presentation p)))
    (list (ep-source-load-keys (car reads) cache sha)
          (ep-retain-read-cells (cadr reads) shake))))

(local (defthm ep-credential-phase-same-envelope
  (implies (ep-credential-phase-ready cache sha issuers request presentation)
    (equal (ep-public-verifier-statements cache issuers request (a7-parse-presentation presentation issuers request))
           (ep-public-verifier-statements sha issuers request (a7-parse-presentation presentation issuers request))))
  :hints (("Goal" :use (:instance ep-public-envelope-on-agreeing-disclosure-cells
                                 (parsed (a7-parse-presentation presentation issuers request)) (other cache))
                  :in-theory (union-theories (theory 'minimal-theory) '(ep-credential-phase-ready))))))

(defun ep-staged-credential-reference-keys (sha issuers request presentation)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (ph (a7-presentation-header request)))
    (append (ep-request-schema-keys (a7-req-credentials request) issuers)
            (ep-public-all-bbs-keys sha issuers request parsed ph (len issuers))
            (ep-public-disclosure-keys sha 0 issuers (nth 0 parsed) request))))

(local (defthm ep-staged-credential-cache-ready
  (implies (ep-credential-phase-ready cache sha issuers request presentation)
    (and (ep-source-snapshot-consistent-p cache sha)
         (ep-read-cells-agree-p (ep-staged-credential-reference-keys sha issuers request presentation) sha cache)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-credential-phase-ready ep-staged-credential-reference-keys ep-read-cells-agree-append))))))

(local (defthm ep-staged-original-support-split
  (implies (ep-credential-phase-ready cache sha issuers request presentation)
    (equal (ep-public-full-reader-support sha shake issuers request presentation p)
           (ep-append-read-support (list (ep-staged-credential-reference-keys sha issuers request presentation) nil)
             (ep-staged-plugin-reads cache sha shake issuers request presentation p))))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
               '(ep-public-full-reader-support ep-staged-credential-reference-keys ep-staged-plugin-reads
                 ep-drive-all-plugin-keys-correct ep-drive-plugin-keys-correct ep-credential-phase-same-envelope))))))

(local (defthm ep-staged-append-agrees
  (implies (and (ep-source-snapshot-consistent-p cache sha) (ep-read-cells-agree-p credential sha cache))
    (ep-read-support-agrees-p (ep-append-read-support (list credential nil) (list sk gk))
       sha shake (ep-source-load-keys sk cache sha) (ep-retain-read-cells gk shake)))
  :hints (("Goal" :use ((:instance ep-source-load-keys-keep-agreement (used credential) (source sha) (keys sk))
                       (:instance ep-source-load-keys-agrees (source sha) (keys sk)))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-read-support-agrees-append ep-read-support-agrees-p ep-agree-with-retained-read-cells
                           ep-read-cells-agree-p car-cons cdr-cons endp (:executable-counterpart equal)))))))

(local (defthm ep-staged-plugin-read-shape
  (equal (list (car (ep-staged-plugin-reads cache sha shake issuers request presentation p))
               (cadr (ep-staged-plugin-reads cache sha shake issuers request presentation p)))
         (ep-staged-plugin-reads cache sha shake issuers request presentation p))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-staged-plugin-reads ep-append-read-support car-cons cdr-cons))))))

(defthm ep-staged-verifier-tables-agree
  (let ((tables (ep-staged-verifier-tables cache sha shake issuers request presentation p)))
    (implies (ep-credential-phase-ready cache sha issuers request presentation)
      (ep-read-support-agrees-p (ep-public-full-reader-support sha shake issuers request presentation p)
                                 sha shake (car tables) (cadr tables))))
  :rule-classes nil
  :hints (("Goal" :use (ep-staged-credential-cache-ready ep-staged-original-support-split ep-staged-plugin-read-shape
                    (:instance ep-staged-append-agrees
                      (credential (ep-staged-credential-reference-keys sha issuers request presentation))
                      (sk (car (ep-staged-plugin-reads cache sha shake issuers request presentation p)))
                      (gk (cadr (ep-staged-plugin-reads cache sha shake issuers request presentation p)))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-staged-verifier-tables car-cons cdr-cons)))))

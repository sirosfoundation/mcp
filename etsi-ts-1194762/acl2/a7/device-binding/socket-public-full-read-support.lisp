; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-credential-read-support")
(include-book "socket-public-plugin-read-support")

;; The finite support is calculated from the source tables, preserving
;; the actual adaptive addresses of every SHA XMD, binding, and SHAKE
;; read. It can contain unused cells on a rejected input.
(defun ep-public-full-reader-support (sha shake issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (ph (a7-presentation-header request))
         (statements (ep-public-verifier-statements sha issuers request parsed))
         (plugins (a7-req-plugins request)))
    (ep-append-read-support
     (list (append (ep-request-schema-keys (a7-req-credentials request) issuers)
                   (ep-public-all-bbs-keys sha issuers request parsed ph (len issuers))
                   (ep-public-disclosure-keys sha 0 issuers (nth 0 parsed) request))
           nil)
     (ep-append-read-support
      (ep-public-all-plugins-read-support sha shake request parsed statements (len plugins))
      (ep-public-plugin-read-support sha shake request parsed statements p)))))

(local
 (defthm ep-full-source-stages-on-agreeing-cells
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (ph (a7-presentation-header request))
          (statements (ep-public-verifier-statements sha issuers request parsed))
          (other-statements (ep-public-verifier-statements other-sha issuers request parsed))
          (n (len (a7-req-plugins request))))
     (implies (ep-read-support-agrees-p
               (ep-public-full-reader-support sha shake issuers request presentation p)
               sha shake other-sha other-shake)
              (and (equal (ep-public-validate-request other-sha request issuers)
                          (ep-public-validate-request sha request issuers))
                   (equal (ep-public-all-bbs other-sha issuers request parsed ph (len issuers))
                          (ep-public-all-bbs sha issuers request parsed ph (len issuers)))
                   (equal other-statements statements)
                   (equal (ep-public-all-plugins other-sha other-shake request parsed other-statements n)
                          (ep-public-all-plugins sha shake request parsed statements n))
                   (equal (ep-prepare-public-device-operands other-sha other-shake issuers request presentation p)
                          (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-request-validation-on-agreeing-schema-cells (other other-sha))
                  (:instance ep-public-all-bbs-on-agreeing-cells
                    (other other-sha) (parsed (a7-parse-presentation presentation issuers request))
                    (ph (a7-presentation-header request)) (n (len issuers)))
                  (:instance ep-public-envelope-on-agreeing-disclosure-cells
                    (other other-sha) (parsed (a7-parse-presentation presentation issuers request)))
                  (:instance ep-public-all-plugins-on-agreeing-cells
                    (parsed (a7-parse-presentation presentation issuers request))
                    (statements (ep-public-verifier-statements sha issuers request
                                  (a7-parse-presentation presentation issuers request)))
                    (n (len (a7-req-plugins request))))
                  ep-prepare-public-device-operands-on-agreeing-plugin-cells)
            :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-public-full-reader-support ep-read-support-agrees-append ep-read-support-agrees-p
                           ep-read-cells-agree-append car-cons cdr-cons))))))

;; This equality keeps every source veto, the source rejection result,
;; and the original unsigned device target when the full reader accepts.
(defthm ep-public-full-reader-on-agreeing-cells
  (implies (ep-read-support-agrees-p (ep-public-full-reader-support sha shake issuers request presentation p)
                                    sha shake other-sha other-shake)
           (equal (ep-public-full-reader other-sha other-shake registry issuers request presentation p)
                  (ep-public-full-reader sha shake registry issuers request presentation p)))
  :rule-classes nil
  :hints (("Goal" :use ep-full-source-stages-on-agreeing-cells
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-public-full-reader ep-public-presentation-accepts)))))

;; First matching entries suffice. Shadowed and unrelated rows can be
;; discarded, and an absent cell remains absent.
(defthm ep-public-full-reader-on-retained-cells
  (let* ((support (ep-public-full-reader-support sha shake issuers request presentation p))
         (sha-cells (ep-retain-read-cells (car support) sha))
         (shake-cells (ep-retain-read-cells (cadr support) shake)))
    (equal (ep-public-full-reader sha-cells shake-cells registry issuers request presentation p)
           (ep-public-full-reader sha shake registry issuers request presentation p)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-public-full-reader-on-agreeing-cells
                         (other-sha (ep-retain-read-cells (car (ep-public-full-reader-support
                                                               sha shake issuers request presentation p)) sha))
                         (other-shake (ep-retain-read-cells (cadr (ep-public-full-reader-support
                                                                   sha shake issuers request presentation p)) shake))))
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-read-support-agrees-p ep-agree-with-retained-read-cells)))))

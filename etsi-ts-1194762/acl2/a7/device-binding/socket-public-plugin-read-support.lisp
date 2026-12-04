; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-full-reader")
(include-book "socket-public-device-read-support")

;; The registry's other plugin verifiers take only their ordinary explicit
;; inputs. The public table arguments occur in the device branch.
(defun ep-public-plugin-read-support (sha shake request parsed statements p)
  (let* ((pe (nth p (a7-req-plugins request)))
         (pid (a7-pe-plugin-id pe))
         (params (a7-pe-params pe))
         (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
         (view (nth p (nth 1 statements)))
         (proof (nth p (nth 1 parsed)))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
    (if (and (equal pid *a7-plugin-id-device-binding*)
             (not (eq bits :invalid))
             (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits))))
        (ep-selected-device-preparation-support sha shake ec view params proof bits)
      (list nil nil))))

(defthm ep-public-plugin-at-on-agreeing-cells
  (implies (ep-read-support-agrees-p
             (ep-public-plugin-read-support sha shake request parsed statements p)
             sha shake other-sha other-shake)
           (equal (ep-public-plugin-at sha shake request parsed statements p)
                  (ep-public-plugin-at other-sha other-shake request parsed statements p)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-selected-device-preparation-support-agrees
                    (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
                    (view (nth p (nth 1 statements)))
                    (params (a7-pe-params (nth p (a7-req-plugins request))))
                    (proof (nth p (nth 1 parsed)))
                    (bits (ep-ecdsa-pop-check-request (a7-cv-attribute (nth p (nth 1 statements)))
                            (a7-pe-params (nth p (a7-req-plugins request)))))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-plugin-at ep-public-plugin-read-support ep-read-only-device-proof-body)))))

;; The finite support covers every slot. On a rejection it can retain
;; cells for slots the short-circuiting verifier does not visit.
(defun ep-public-all-plugins-read-support (sha shake request parsed statements n)
  (if (zp n)
      (list nil nil)
    (ep-append-read-support
     (ep-public-all-plugins-read-support sha shake request parsed statements (1- n))
     (ep-public-plugin-read-support sha shake request parsed statements (1- n)))))

(defthm ep-public-all-plugins-on-agreeing-cells
  (implies (ep-read-support-agrees-p
             (ep-public-all-plugins-read-support sha shake request parsed statements n)
             sha shake other-sha other-shake)
           (equal (ep-public-all-plugins sha shake request parsed statements n)
                  (ep-public-all-plugins other-sha other-shake request parsed statements n)))
  :rule-classes nil
  :hints (("Goal"
           :induct (ep-public-all-plugins-read-support sha shake request parsed statements n)
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-all-plugins ep-public-all-plugins-read-support ep-read-support-agrees-append)))
          (and stable-under-simplificationp
               '(:use ((:instance ep-public-plugin-at-on-agreeing-cells (p (1- n))))))))

(defthm ep-prepare-public-device-operands-on-agreeing-plugin-cells
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (statements (ep-public-verifier-statements sha issuers request parsed)))
    (implies (and (equal (ep-public-verifier-statements other-sha issuers request parsed) statements)
                  (ep-read-support-agrees-p
                    (ep-public-plugin-read-support sha shake request parsed statements p)
                    sha shake other-sha other-shake))
             (equal (ep-prepare-public-device-operands sha shake issuers request presentation p)
                    (ep-prepare-public-device-operands other-sha other-shake issuers request presentation p))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-selected-device-preparation-support-agrees
                    (ec (a7-env-context (a7-req-nonce request) (nth 0 (ep-public-verifier-statements sha issuers request
                      (a7-parse-presentation presentation issuers request))) p))
                    (view (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                      (a7-parse-presentation presentation issuers request)))))
                    (params (a7-pe-params (nth p (a7-req-plugins request))))
                    (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                    (bits (ep-ecdsa-pop-check-request (a7-cv-attribute (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                      (a7-parse-presentation presentation issuers request)))))
                            (a7-pe-params (nth p (a7-req-plugins request)))))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-prepare-public-device-operands ep-public-plugin-read-support)))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-eph-rows")

;; The designated device slot and issuer row are part of registration.
(defun ep-public-device-slot-registered-p (issuers request p)
  (let* ((plugins (a7-req-plugins request))
         (entry (nth p plugins))
         (k (a7-pe-credential entry)))
    (and (natp p) (< p (len plugins))
         (equal (a7-pe-plugin-id entry) *a7-plugin-id-device-binding*)
         (natp k) (< k (len issuers)))))

;; Keep all credential and plugin vetoes from the original full verifier.
;; The singleton result carries the original unsigned device signing input.
(defun ep-public-full-reader (sha shake registry issuers request presentation p)
  (if (and (ep-public-device-slot-registered-p issuers request p)
           (ep-public-presentation-accepts sha shake registry issuers request presentation))
      (ep-check-public-device-operands
       (ep-prepare-public-device-operands sha shake issuers request presentation p))
    :invalid))

(defthm ep-public-full-reader-result
  (equal (ep-public-full-reader sha shake registry issuers request presentation p)
         (if (and (ep-public-device-slot-registered-p issuers request p)
                  (ep-public-presentation-accepts sha shake registry issuers request presentation))
             (list (nth 2 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))
           :invalid))
  :rule-classes nil
  :hints (("Goal" :use ep-public-full-acceptance-selected-operands
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-public-full-reader ep-public-device-slot-registered-p)))))

(defthm ep-public-full-reader-accepts-iff
  (implies (ep-public-device-slot-registered-p issuers request p)
           (iff (not (mm-failp (ep-public-full-reader sha shake registry issuers request presentation p)))
                (ep-public-presentation-accepts sha shake registry issuers request presentation)))
  :rule-classes nil
  :hints (("Goal" :use ep-public-full-reader-result
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(mm-failp (:executable-counterpart equal))))))

(defthm ep-public-full-reader-target-iff
  (iff (equal (ep-public-full-reader sha shake registry issuers request presentation p) (list target))
       (and (ep-public-device-slot-registered-p issuers request p)
            (ep-public-presentation-accepts sha shake registry issuers request presentation)
            (equal target (nth 2 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))))
  :rule-classes nil
  :hints (("Goal" :use ep-public-full-reader-result
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(car-cons (:executable-counterpart equal))))))

;; The byte-indexed world stores replies at octet-string keys. This typing
;; ensures a successful read yields an octet-string signing target even
;; though the logical ACL2 reader also admits arbitrary Lisp alists.
(defun ep-public-octet-key-table-p (table)
  (if (endp table)
      (null table)
    (and (consp (car table)) (mm-octetsp (caar table))
         (ep-public-octet-key-table-p (cdr table)))))

(local
 (defthm ep-successful-sha-lookup-has-octet-key
   (implies (and (ep-public-octet-key-table-p sha) (not (mm-failp (ep-read-only-sha256 sha key))))
            (mm-octetsp key))
   :hints (("Goal" :induct (assoc-equal key sha)
                   :in-theory (e/d (ep-public-octet-key-table-p ep-read-only-sha256 mm-failp)
                                   (mm-octetsp))))))

(local
 (defthm ep-successful-device-preparation-has-octet-message
   (let ((out (ep-read-only-prepare-device sha shake ec view params proof bits)))
     (implies (and (ep-public-octet-key-table-p sha) (not (mm-failp out)))
              (mm-octetsp (nth 2 out))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-successful-sha-lookup-has-octet-key
                     (key (ep-device-message-from-proof ec view params
                       (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                         (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params)))))))
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-read-only-prepare-device ep-read-only-device-inputs
                          ep-read-only-device-observation ep-logical-device-address mm-failp
                          nth-0-cons car-cons))))))

(defthm ep-public-full-reader-octet-target
  (implies (and (ep-public-octet-key-table-p sha)
                (equal (ep-public-full-reader sha shake registry issuers request presentation p) (list target)))
           (mm-octetsp target))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-full-reader-target-iff ep-public-full-acceptance-selected-operands
                 (:instance ep-public-eph-checked-device-rows
                   (device (ep-prepare-public-device-operands sha shake issuers request presentation p)))
                 ep-public-eph-selected-device-rows
                 (:instance ep-successful-device-preparation-has-octet-message
                   (ec (a7-env-context (a7-req-nonce request)
                         (nth 0 (ep-public-verifier-statements sha issuers request
                           (a7-parse-presentation presentation issuers request))) p))
                   (view (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                               (a7-parse-presentation presentation issuers request)))))
                   (params (a7-pe-params (nth p (a7-req-plugins request))))
                   (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                   (bits (nth 2 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p nth car-cons cdr-cons mm-failp)))))

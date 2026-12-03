; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "accepted-bytes")
(include-book "logical-first")

(defun ep-retained-device-inputs (issuers request parsed p)
  (let* ((pe (nth p (a7-req-plugins request)))
         (statements (a7-verifier-statements issuers request parsed))
         (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
         (view (nth p (nth 1 statements)))
         (params (a7-pe-params pe))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
    (ep-device-proof-inputs ec view params (nth p (nth 1 parsed)) bits)))

;; Export the existing logical address as the exact six octet strings read by
;; the canonical message and binding-tail readers.
(defun ep-accepted-device-logical-key (registry issuers request presentation p)
  (if (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
           (natp p) (< p (len (a7-req-plugins request)))
           (equal (a7-pe-plugin-id (nth p (a7-req-plugins request)))
                  *a7-plugin-id-device-binding*))
      (let* ((parsed (a7-parse-presentation presentation issuers request))
             (inputs (ep-retained-device-inputs issuers request parsed p)))
        (ep-logical-device-address (nth 2 inputs) (nth 0 inputs)))
    :invalid))

(local
 (defthm ep-binding-digest-of-checked-inputs-key
   (let* ((input (ep-device-proof-inputs ec view params proof bits))
          (key (ep-logical-device-address (nth 2 input) (nth 0 input))))
     (implies (not (mm-failp input))
              (equal (a7-sha256 (ep-binding-input-from-logical-address key)) (nth 6 input))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-proof-inputs-bound-message
                  (:instance ep-logical-address-encodes-binding-input
                             (msg (nth 2 (ep-device-proof-inputs ec view params proof bits)))
                             (pr (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                  (:instance ep-binding-digest-as-sha256
                             (msg (nth 2 (ep-device-proof-inputs ec view params proof bits)))
                             (k (ep-pr-k-oct (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                             (tr (ep-pr-tr-ann (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                             (oc (ep-pr-oc-first-oct (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                             (link (ep-pr-link-oct (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                             (sm (ep-pr-sm-first-oct (nth 0 (ep-device-proof-inputs ec view params proof bits))))))
            :in-theory (union-theories (theory 'ground-zero)
                                       '(ep-proof-binding-digest))))))

(local
 (defthm ep-checked-inputs-key-shape
   (let* ((input (ep-device-proof-inputs ec view params proof bits))
          (pr (nth 0 input))
          (decoded (nth 1 input))
          (key (ep-logical-device-address (nth 2 input) pr)))
     (implies (not (mm-failp input))
              (and (equal (nth 0 key) (nth 2 input))
                   (equal (len key) 6)
                   (equal (len (nth 1 key)) 33)
                   (equal (len (nth 2 key)) (* 81 (nfix (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded)))))
                   (equal (len (nth 3 key)) 297)
                   (equal (len (nth 4 key)) 396)
                   (equal (len (nth 5 key)) 59136)
                   (equal (a7-sha256 (ep-binding-input-from-logical-address key)) (nth 6 input)))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-proof-inputs-bound-message ep-binding-digest-of-checked-inputs-key
                  (:instance ep-parse-proof-shape
                             (reps (nth 2 (nth 1 (ep-device-proof-inputs ec view params proof bits))))
                             (b-c (nth 3 (nth 1 (ep-device-proof-inputs ec view params proof bits))))
                             (b-f (nth 4 (nth 1 (ep-device-proof-inputs ec view params proof bits))))))
            :in-theory (union-theories (theory 'ground-zero) '(ep-logical-device-address))))))

;; This producer retains the signing message and the exact first-message octet
;; strings used to compute the accepted verifier's binding challenge digest.
(defthm ep-accepted-device-logical-key-from-bytes
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
         (view (nth p (nth 1 statements)))
         (params (a7-pe-params pe))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
         (proof (nth p (nth 1 parsed)))
         (input (ep-device-proof-inputs ec view params proof bits))
         (key (ep-accepted-device-logical-key registry issuers request presentation p)))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (equal key (ep-logical-device-address (nth 2 input) (nth 0 input)))
                  (equal (nth 0 key) (nth 2 input))
                  (equal (len key) 6)
                  (equal (len (nth 1 key)) 33)
                  (equal (len (nth 2 key))
                         (* 81 (nfix (* 2 (ep-limbs-per-coordinate bits) (nth 2 (nth 1 input))))))
                  (equal (len (nth 3 key)) 297)
                  (equal (len (nth 4 key)) 396)
                  (equal (len (nth 5 key)) 59136)
                  (equal (a7-sha256 (ep-binding-input-from-logical-address key)) (nth 6 input)))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (union-theories (theory 'ground-zero)
                                      '(ep-accepted-device-logical-key ep-retained-device-inputs))
           :use (ep-accepted-device-inputs-from-bytes
                 (:instance ep-checked-inputs-key-shape
                            (ec (a7-env-context (a7-req-nonce request)
                                                 (nth 0 (a7-verifier-statements issuers request
                                                         (a7-parse-presentation presentation issuers request))) p))
                            (view (nth p (nth 1 (a7-verifier-statements issuers request
                                                 (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                            (bits (ep-ecdsa-pop-check-request
                                   (a7-cv-attribute (nth p (nth 1 (a7-verifier-statements issuers request
                                                       (a7-parse-presentation presentation issuers request)))))
                                   (a7-pe-params (nth p (a7-req-plugins request))))))))))

(local
 (defthm ep-checked-inputs-key-read-first
   (let* ((inputs (ep-device-proof-inputs ec view params proof bits))
          (decoded (nth 1 inputs))
          (pr (nth 0 inputs))
          (msg (nth 2 inputs)))
     (implies (and (not (mm-failp inputs)) (not (mm-failp msg)))
              (equal (ep-decode-logical-first (ep-logical-device-address msg pr)
                                              (* 2 (ep-limbs-per-coordinate bits)) (nth 2 decoded))
                     (ep-parsed-first pr))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-proof-inputs-bound-message
                  (:instance ep-decode-logical-first-of-checked-message
                             (reps (nth 2 (nth 1 (ep-device-proof-inputs ec view params proof bits))))
                             (b-c (nth 3 (nth 1 (ep-device-proof-inputs ec view params proof bits))))
                             (b-f (nth 4 (nth 1 (ep-device-proof-inputs ec view params proof bits))))))
            :in-theory (theory 'minimal-theory)))))

;; Actual acceptance is enough to reconstruct the full first message using
;; the same G1, Tom-256, and P-256 point readers as the verifier's wire parser.
(defthm ep-accepted-device-logical-key-read-first
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (view (nth p (nth 1 statements)))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) (a7-pe-params pe)))
         (inputs (ep-retained-device-inputs issuers request parsed p))
         (key (ep-accepted-device-logical-key registry issuers request presentation p)))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (equal (ep-decode-logical-first key (* 2 (ep-limbs-per-coordinate bits))
                                             (nth 2 (nth 1 inputs)))
                    (ep-parsed-first (nth 0 inputs)))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-accepted-device-logical-key ep-retained-device-inputs))
           :use (ep-accepted-device-inputs-from-bytes
                 (:instance ep-checked-inputs-key-read-first
                            (ec (a7-env-context (a7-req-nonce request)
                                                 (nth 0 (a7-verifier-statements issuers request
                                                         (a7-parse-presentation presentation issuers request))) p))
                            (view (nth p (nth 1 (a7-verifier-statements issuers request
                                                 (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                            (bits (ep-ecdsa-pop-check-request
                                   (a7-cv-attribute (nth p (nth 1 (a7-verifier-statements issuers request
                                                       (a7-parse-presentation presentation issuers request)))))
                                   (a7-pe-params (nth p (a7-req-plugins request))))))))))

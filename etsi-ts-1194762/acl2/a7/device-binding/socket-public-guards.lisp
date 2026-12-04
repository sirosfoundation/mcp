; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-link")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

(local
 (defthm ep-device-representative-canonical
   (implies (not (mm-failp (ep-device-message-representative message)))
            (and (natp (ep-device-message-representative message))
                 (< (ep-device-message-representative message) *ep-p256-n*)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable ep-device-message-representative)))))

(local
 (defthm ep-nonce-x-canonical
   (implies (ep-p256-point-p point)
            (and (natp (mod (car point) *ep-p256-n*))
                 (< (mod (car point) *ep-p256-n*) *ep-p256-n*)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable ep-p256-point-p ep-affine-point-p)))))

(local
 (defthm ep-successful-device-inputs-have-representative
   (let ((inputs (ep-device-proof-inputs ec view params proof bits)))
     (implies (not (mm-failp inputs))
              (not (mm-failp (nth 3 inputs)))))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (e/d (ep-device-proof-inputs)
                            (ep-decode-params ep-parse-ecdsa-pop-proof
                             ep-device-message-representative ep-device-message-from-proof
                             ep-proof-binding-digest ep-ecdsa-pop-challenges ep-p256-scale
                             ep-pr-k ep-limbs-per-coordinate pfield::inv mod))))))

(local
 (defthm ep-device-verify-public-guards
   (let* ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
          (inputs (ep-device-proof-inputs ec view params proof bits))
          (pr (nth 0 inputs))
          (decoded (nth 1 inputs))
          (message (nth 2 inputs))
          (representative (nth 3 inputs))
          (nonce-x (nth 4 inputs)))
     (implies (equal (ep-device-verify ec view params proof) nil)
              (and (not (mm-failp inputs))
                   (not (eq bits :invalid))
                   (ep-limb-bits-p bits)
                   (ep-valid-transfer-config-p bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded))
                   (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits)))
                   (ep-p256-point-p (ep-pr-k pr))
                   (equal representative (ep-device-message-representative message))
                   (posp representative) (< representative *ep-p256-n*)
                   (equal nonce-x (mod (car (ep-pr-k pr)) *ep-p256-n*))
                   (posp nonce-x) (< nonce-x *ep-p256-n*))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-verify-acceptance
                  (:instance ep-device-proof-body-checks
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
                  (:instance ep-device-proof-inputs-bound-message
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
                  (:instance ep-successful-device-inputs-have-representative
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
                  (:instance ep-ecdsa-pop-check-request-shape (attr (a7-cv-attribute view)))
                  (:instance ep-parse-proof-shape
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
                             (reps (nth 2 (ep-decode-params params)))
                             (b-c (nth 3 (ep-decode-params params)))
                             (b-f (nth 4 (ep-decode-params params))))
                  (:instance ep-device-representative-canonical
                             (message (nth 2 (ep-device-proof-inputs
                                              ec view params proof
                                              (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))))
                  (:instance ep-nonce-x-canonical
                             (point (ep-pr-k (nth 0 (ep-device-proof-inputs
                                                     ec view params proof
                                                     (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-proof-body-accepted posp natp))))))

(defthm ep-verified-socket-public-guards
  (let* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (pe (nth p (a7-req-plugins request)))
         (view (nth p (nth 1 statements)))
         (params (a7-pe-params pe))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
         (inputs (ep-retained-device-inputs issuers request parsed p))
         (pr (nth 0 inputs))
         (decoded (nth 1 inputs))
         (message (nth 2 inputs))
         (representative (nth 3 inputs))
         (nonce-x (nth 4 inputs)))
    (implies (not (mm-failp accepted))
             (and (not (mm-failp inputs))
                  (not (eq bits :invalid))
                  (ep-limb-bits-p bits)
                  (ep-valid-transfer-config-p bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded))
                  (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits)))
                  (ep-p256-point-p (ep-pr-k pr))
                  (equal representative (ep-device-message-representative message))
                  (posp representative) (< representative *ep-p256-n*)
                  (equal nonce-x (mod (car (ep-pr-k pr)) *ep-p256-n*))
                  (posp nonce-x) (< nonce-x *ep-p256-n*))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-link-check
                 (:instance ep-device-verify-public-guards
                            (ec (a7-env-context
                                 (a7-req-nonce request)
                                 (nth 0 (a7-verifier-statements issuers request
                                            (a7-parse-presentation presentation issuers request)))
                                 p))
                            (view (nth p (nth 1 (a7-verifier-statements issuers request
                                                 (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))))
           :in-theory (union-theories (theory 'minimal-theory) '(ep-retained-device-inputs)))))

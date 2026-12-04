; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-link")

;; The six equalities of the actual A.7.2.7.5 curve check, in wire order.
(defthm ep-on-curve-verify-linear-checks
  (acl2::b* (((list cx cy) c-xy)
             ((list c2 c3 c4 a1 a2 a3 a4 a5 a6) oc-first)
             ((list z0 z1 z2 z3 z4 z5 z6 z7) oc-z)
             (l-oc (ep-tom-sub (ep-tom-add (ep-tom-sub c4 c3) (ep-tom-scale cx 3))
                               (ep-tom-scale *ep-tom-gt* *ep-p256-b*))))
    (implies (equal (ep-on-curve-verify c-xy oc-first e oc-z) :valid)
             (and (equal (ep-commit-t z0 z1) (ep-tom-add a1 (ep-tom-scale cx e)))
                  (equal (ep-commit-t z2 z3) (ep-tom-add a2 (ep-tom-scale cy e)))
                  (equal (ep-tom-add (ep-tom-scale cx z0) (ep-tom-scale *ep-tom-ht* z4))
                         (ep-tom-add a3 (ep-tom-scale c2 e)))
                  (equal (ep-tom-add (ep-tom-scale c2 z0) (ep-tom-scale *ep-tom-ht* z5))
                         (ep-tom-add a4 (ep-tom-scale c3 e)))
                  (equal (ep-tom-add (ep-tom-scale cy z2) (ep-tom-scale *ep-tom-ht* z6))
                         (ep-tom-add a5 (ep-tom-scale c4 e)))
                  (equal (ep-tom-scale *ep-tom-ht* z7)
                         (ep-tom-add a6 (ep-tom-scale l-oc e))))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-on-curve-verify ep-tom-challenge-check)))))

(local
 (defthm ep-device-verify-on-curve-check
   (let* ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
          (inputs (ep-device-proof-inputs ec view params proof bits))
          (pr (nth 0 inputs)))
     (implies (equal (ep-device-verify ec view params proof) nil)
              (and (not (mm-failp inputs))
                   (equal (ep-on-curve-verify
                           (ep-fold-tom-commitments (ep-pr-t pr) bits)
                           (ep-pr-oc-first pr)
                           (nth 1 (nth 7 inputs))
                           (ep-pr-oc-z pr))
                          :valid))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-verify-acceptance
                  (:instance ep-device-proof-body-checks
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-proof-body-accepted))))))

;; Use the curve challenge and response of the selected presentation itself.
(defthm ep-verified-socket-on-curve-check
  (let* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (pe (nth p (a7-req-plugins request)))
         (view (nth p (nth 1 statements)))
         (params (a7-pe-params pe))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
         (inputs (ep-retained-device-inputs issuers request parsed p))
         (pr (nth 0 inputs)))
    (implies (not (mm-failp accepted))
             (and (not (mm-failp inputs))
                  (equal (ep-on-curve-verify
                          (ep-fold-tom-commitments (ep-pr-t pr) bits)
                          (ep-pr-oc-first pr)
                          (nth 1 (nth 7 inputs))
                          (ep-pr-oc-z pr))
                         :valid))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-link-check
                 (:instance ep-device-verify-on-curve-check
                            (ec (a7-env-context
                                 (a7-req-nonce request)
                                 (nth 0 (a7-verifier-statements issuers request
                                            (a7-parse-presentation presentation issuers request)))
                                 p))
                            (view (nth p (nth 1 (a7-verifier-statements issuers request
                                                 (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-retained-device-inputs)))))

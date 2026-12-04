; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-link")

;; The actual scalar-multiplication round conditions, including its selected
;; opening and its PA check in C_W, C_V, C_U order.
(defthm ep-sm-round-verify-checks
  (let* ((scaled (ep-p256-scale k-point alpha))
         (c-u (take 2 first))
         (c-v (take 2 (nthcdr 2 first))))
    (implies (equal (ep-sm-round-verify k-point c-w first alpha rr pa-z bit e) :valid)
             (and (not (equal alpha 0))
                  (< alpha *ep-p256-n*)
                  (or (equal bit 0) (equal bit 1))
                  (not (eq scaled :identity))
                  (equal (ep-commit-point scaled rr) (if (equal bit 0) c-u c-v))
                  (equal (ep-pa-verify (append c-w c-v c-u) (nthcdr 4 first) e pa-z) :valid))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory) '(ep-sm-round-verify)))))

(local
 (defun ep-sm-round-at-induct (i rounds bits es)
   (if (or (zp i) (endp rounds))
       (list bits es)
     (ep-sm-round-at-induct (1- i) (cdr rounds) (cdr bits) (cdr es)))))

(defthm ep-verified-sm-round-at
  (acl2::b* (((list first alpha rr pa-z) (nth i rounds)))
    (implies (and (natp i) (< i (len rounds))
                  (equal (ep-verify-sm-rounds k-point c-w rounds bits es) :valid))
             (equal (ep-sm-round-verify k-point c-w first alpha rr pa-z (nth i bits) (nth i es))
                    :valid)))
  :rule-classes nil
  :hints (("Goal"
           :induct (ep-sm-round-at-induct i rounds bits es)
           :in-theory (e/d (ep-verify-sm-rounds) (ep-sm-round-verify)))))

(local
 (defthm ep-device-verify-sm-rounds-check
   (let* ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
          (inputs (ep-device-proof-inputs ec view params proof bits))
          (pr (nth 0 inputs))
          (words (nth 7 inputs)))
     (implies (equal (ep-device-verify ec view params proof) nil)
              (and (not (mm-failp inputs))
                   (equal (len (ep-pr-sm pr)) *ep-sm-rounds*)
                   (equal (ep-verify-sm-rounds (ep-pr-k pr) (take 2 (ep-pr-link pr)) (ep-pr-sm pr)
                                               (nth 3 words) (nth 4 words))
                          :valid))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-verify-acceptance
                  (:instance ep-device-proof-body-checks
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
                  (:instance ep-device-proof-inputs-bound-message
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
                  (:instance ep-parse-proof-shape
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
                             (reps (nth 2 (ep-decode-params params)))
                             (b-c (nth 3 (ep-decode-params params)))
                             (b-f (nth 4 (ep-decode-params params)))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-proof-body-accepted))))))

(defthm ep-verified-socket-sm-rounds
  (let* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (inputs (ep-retained-device-inputs issuers request parsed p))
         (pr (nth 0 inputs))
         (words (nth 7 inputs)))
    (implies (not (mm-failp accepted))
             (and (not (mm-failp inputs))
                  (equal (len (ep-pr-sm pr)) *ep-sm-rounds*)
                  (equal (ep-verify-sm-rounds (ep-pr-k pr) (take 2 (ep-pr-link pr)) (ep-pr-sm pr)
                                              (nth 3 words) (nth 4 words))
                         :valid))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-link-check
                 (:instance ep-device-verify-sm-rounds-check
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

;; A successful selected proof supplies the actual round check for every
;; element of the original 128-round vector, at the same indexed public words.
(defthm ep-verified-socket-sm-round-at
  (acl2::b* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
             (parsed (a7-parse-presentation presentation issuers request))
             (inputs (ep-retained-device-inputs issuers request parsed p))
             (pr (nth 0 inputs))
             (words (nth 7 inputs))
             ((list first alpha rr pa-z) (nth i (ep-pr-sm pr))))
    (implies (and (not (mm-failp accepted)) (natp i) (< i *ep-sm-rounds*))
             (equal (ep-sm-round-verify (ep-pr-k pr) (take 2 (ep-pr-link pr))
                                        first alpha rr pa-z (nth i (nth 3 words)) (nth i (nth 4 words)))
                    :valid)))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-sm-rounds
                 (:instance ep-verified-sm-round-at
                            (k-point (ep-pr-k (nth 0 (ep-retained-device-inputs issuers request
                                                      (a7-parse-presentation presentation issuers request) p))))
                            (c-w (take 2 (ep-pr-link (nth 0 (ep-retained-device-inputs issuers request
                                                             (a7-parse-presentation presentation issuers request) p)))))
                            (rounds (ep-pr-sm (nth 0 (ep-retained-device-inputs issuers request
                                                       (a7-parse-presentation presentation issuers request) p))))
                            (bits (nth 3 (nth 7 (ep-retained-device-inputs issuers request
                                                 (a7-parse-presentation presentation issuers request) p))))
                            (es (nth 4 (nth 7 (ep-retained-device-inputs issuers request
                                               (a7-parse-presentation presentation issuers request) p))))))
           :in-theory (theory 'minimal-theory))))

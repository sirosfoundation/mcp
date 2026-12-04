; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-projection")

;; These are the eight actual source equalities, in proof-field order.
(defthm ep-pa-verify-linear-checks
  (acl2::b* (((list ct t1 t2 t3 t4 t5 t6 u1 u2 u3) ann)
             ((list z-t z-rt z-f z-rf z-e1 z-e2 z-g z-rg z-e3 v1 v2 v3) pa-z)
             ((list f1 p1 p2 f3 p3) (ep-pa-derived c)))
    (implies (equal (ep-pa-verify c ann e pa-z) :valid)
             (and (not (eq u1 :identity))
                  (equal (ep-commit-t z-t z-rt) (ep-tom-add t1 (ep-tom-scale ct e)))
                  (equal (ep-commit-t z-f z-rf) (ep-tom-add t2 (ep-tom-scale f1 e)))
                  (equal (ep-tom-add (ep-tom-scale f1 z-t) (ep-tom-scale *ep-tom-ht* z-e1))
                         (ep-tom-add t3 (ep-tom-scale p1 e)))
                  (equal (ep-tom-add (ep-tom-scale ct z-t) (ep-tom-scale *ep-tom-ht* z-e2))
                         (ep-tom-add t4 (ep-tom-scale p2 e)))
                  (equal (ep-commit-t z-g z-rg) (ep-tom-add t5 (ep-tom-scale f3 e)))
                  (equal (ep-tom-add (ep-tom-scale ct z-g) (ep-tom-scale *ep-tom-ht* z-e3))
                         (ep-tom-add t6 (ep-tom-scale p3 e)))
                  (equal (ep-tom-scale *ep-tom-gt* v3) (ep-tom-add u3 (ep-tom-scale u1 e)))
                  (equal (ep-tom-add (ep-tom-scale f1 v1) (ep-tom-scale *ep-tom-ht* v2))
                         (ep-tom-add u2 (ep-tom-scale u1 e))))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-pa-verify ep-tom-challenge-check)))))

(local
 (defthm ep-device-verify-link-check
   (let* ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
          (inputs (ep-device-proof-inputs ec view params proof bits))
          (pr (nth 0 inputs)))
     (implies (equal (ep-device-verify ec view params proof) nil)
              (and (not (mm-failp inputs))
                   (equal (ep-pa-verify
                           (append (ep-fold-tom-commitments (ep-pr-t pr) bits)
                                   (ep-commit-point (nth 5 inputs) '(0 0))
                                   (take 2 (ep-pr-link pr)))
                           (nthcdr 2 (ep-pr-link pr))
                           (nth 2 (nth 7 inputs))
                           (ep-pr-link-z pr))
                          :valid))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-verify-acceptance
                  (:instance ep-device-proof-body-checks
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-proof-body-accepted))))))

;; Acceptance of the actual selected socket entry supplies these checks at
;; the same parsed presentation and verifier statement, without asking for
;; acceptance of the other BBS credentials or plugins.
(defthm ep-verified-socket-link-check
  (let* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
         (view (nth p (nth 1 statements)))
         (params (a7-pe-params pe))
         (proof (nth p (nth 1 parsed)))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
         (inputs (ep-retained-device-inputs issuers request parsed p))
         (pr (nth 0 inputs)))
    (implies (not (mm-failp accepted))
             (and (equal accepted (ep-verifier-envelope-data issuers request parsed p))
                  (equal (a7-validate-request request issuers) :valid)
                  (not (eq parsed :invalid))
                  (not (mm-failp statements))
                  (natp p) (< p (len (a7-req-plugins request)))
                  (natp k) (< k (len issuers))
                  (not (mm-failp (a7-verify-bbs-proofs
                                  k (list (nth k issuers)) (list (nth k (nth 0 parsed)))
                                  request (a7-presentation-header request))))
                  (equal (ep-device-verify ec view params proof) nil)
                  (not (mm-failp inputs))
                  (equal (ep-pa-verify
                          (append (ep-fold-tom-commitments (ep-pr-t pr) bits)
                                  (ep-commit-point (nth 5 inputs) '(0 0))
                                  (take 2 (ep-pr-link pr)))
                          (nthcdr 2 (ep-pr-link pr))
                          (nth 2 (nth 7 inputs))
                          (ep-pr-link-z pr))
                         :valid))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-device-verify-link-check
                            (ec (a7-env-context
                                 (a7-req-nonce request)
                                 (nth 0 (a7-verifier-statements issuers request
                                            (a7-parse-presentation presentation issuers request)))
                                 p))
                            (view (nth p (nth 1 (a7-verifier-statements issuers request
                                                 (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(ep-verify-socket-presentation ep-retained-device-inputs
                         mm-failp natp (:e integerp) (:e <))))))

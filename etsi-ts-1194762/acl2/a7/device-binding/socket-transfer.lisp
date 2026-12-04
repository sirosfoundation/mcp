; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-link")

;; The two actual group equations and three integer bounds in A.7.2.7.2.
(defthm ep-transfer-verify-checks
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens)))
    (implies (equal (ep-transfer-verify d tm k1 k2 c z s1 s2 bits b-c b-f) :valid)
             (and (<= (expt 2 (+ bits b-c)) z)
                  (< z (expt 2 (+ bits b-c b-f)))
                  (< c (expt 2 b-c))
                  (not (mm-failp gens))
                  (equal (mm-g1-add (mm-g1-mul y0 z) (mm-g1-mul y1 s1))
                         (mm-g1-add k1 (mm-g1-mul d c)))
                  (equal (ep-commit-t z s2) (ep-tom-add k2 (ep-tom-scale tm c))))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory) '(ep-transfer-verify)))))

(local
 (defun ep-transfer-entry-induct (offset index entries challenges)
   (if (or (zp offset) (endp entries))
       (list index challenges)
     (ep-transfer-entry-induct (1- offset) (1+ index) (cdr entries) (cdr challenges)))))

;; Project one accepted source invocation with the same flattened row,
;; corresponding challenge, and limb at floor((index + offset) / reps).
(defthm ep-verified-transfer-entry-at
  (acl2::b* (((list k1 k2 z s1 s2) (nth offset entries))
             (j (floor (+ index offset) reps)))
    (implies (and (natp index)
                  (natp offset)
                  (< offset (len entries))
                  (equal (ep-verify-transfer-entries index entries challenges d tm reps bits b-c b-f) :valid))
             (equal (ep-transfer-verify (nth j d) (nth j tm) k1 k2 (nth offset challenges)
                                        z s1 s2 bits b-c b-f)
                    :valid)))
  :rule-classes nil
  :hints (("Goal"
           :induct (ep-transfer-entry-induct offset index entries challenges)
           :in-theory (e/d (ep-verify-transfer-entries) (floor ep-transfer-verify)))))

(local
 (defthm ep-device-verify-transfer-entries
   (let* ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
          (inputs (ep-device-proof-inputs ec view params proof bits))
          (pr (nth 0 inputs))
          (decoded (nth 1 inputs))
          (challenges (nth 7 inputs)))
     (implies (equal (ep-device-verify ec view params proof) nil)
              (and (not (mm-failp inputs))
                   (equal (ep-verify-transfer-entries 0 (ep-pr-entries pr) (nth 0 challenges)
                                                      (a7-cv-commitments view) (ep-pr-t pr)
                                                      (nth 2 decoded) bits (nth 3 decoded) (nth 4 decoded))
                          :valid))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-verify-acceptance
                  (:instance ep-device-proof-body-checks
                             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-proof-body-accepted))))))

(defthm ep-verified-socket-transfer-entries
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
         (challenges (nth 7 inputs)))
    (implies (not (mm-failp accepted))
             (and (not (mm-failp inputs))
                  (equal (ep-verify-transfer-entries 0 (ep-pr-entries pr) (nth 0 challenges)
                                                     (a7-cv-commitments view) (ep-pr-t pr)
                                                     (nth 2 decoded) bits (nth 3 decoded) (nth 4 decoded))
                         :valid))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-link-check
                 (:instance ep-device-verify-transfer-entries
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

;; Project any requested admitted row from actual selected presentation acceptance.
(defthm ep-verified-socket-transfer-check-at
  (acl2::b* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
             (parsed (a7-parse-presentation presentation issuers request))
             (statements (a7-verifier-statements issuers request parsed))
             (pe (nth p (a7-req-plugins request)))
             (view (nth p (nth 1 statements)))
             (params (a7-pe-params pe))
             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
             (inputs (ep-retained-device-inputs issuers request parsed p))
             (pr (nth 0 inputs))
             (decoded (nth 1 inputs))
             (challenges (nth 7 inputs))
             (reps (nth 2 decoded))
             ((list k1 k2 z s1 s2) (nth offset (ep-pr-entries pr)))
             (j (floor offset reps)))
    (implies (and (not (mm-failp accepted))
                  (natp offset)
                  (< offset (len (ep-pr-entries pr))))
             (equal (ep-transfer-verify (nth j (a7-cv-commitments view)) (nth j (ep-pr-t pr))
                                        k1 k2 (nth offset (nth 0 challenges)) z s1 s2
                                        bits (nth 3 decoded) (nth 4 decoded))
                    :valid)))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-transfer-entries
                 (:instance ep-verified-transfer-entry-at
                            (index 0)
                            (entries (ep-pr-entries
                                      (nth 0 (ep-retained-device-inputs issuers request
                                              (a7-parse-presentation presentation issuers request) p))))
                            (challenges (nth 0 (nth 7 (ep-retained-device-inputs issuers request
                                                      (a7-parse-presentation presentation issuers request) p))))
                            (d (a7-cv-commitments
                                (nth p (nth 1 (a7-verifier-statements issuers request
                                              (a7-parse-presentation presentation issuers request))))))
                            (tm (ep-pr-t (nth 0 (ep-retained-device-inputs issuers request
                                                (a7-parse-presentation presentation issuers request) p))))
                            (reps (nth 2 (nth 1 (ep-retained-device-inputs issuers request
                                                 (a7-parse-presentation presentation issuers request) p))))
                            (bits (ep-ecdsa-pop-check-request
                                   (a7-cv-attribute
                                    (nth p (nth 1 (a7-verifier-statements issuers request
                                                  (a7-parse-presentation presentation issuers request)))))
                                   (a7-pe-params (nth p (a7-req-plugins request)))))
                            (b-c (nth 3 (nth 1 (ep-retained-device-inputs issuers request
                                                (a7-parse-presentation presentation issuers request) p))))
                            (b-f (nth 4 (nth 1 (ep-retained-device-inputs issuers request
                                                (a7-parse-presentation presentation issuers request) p))))))
           :in-theory (union-theories (theory 'minimal-theory) '(natp fix acl2::fold-consts-in-+ acl2::unicity-of-0)))))

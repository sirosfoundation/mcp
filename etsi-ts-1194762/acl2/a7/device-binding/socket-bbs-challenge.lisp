; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-bbs-pairing")

;; The CD7 original fields and actual recomputed first messages which form
;; the single proof-challenge hash input.
(defun ep-cd7-proof-challenge-preimage (pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (proof-result (octets-to-proof proof))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         (rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                             (nth 0 commitment-gens) (nth 1 commitment-gens)
                             domain disclosed-scalars disclosed-indexes commitment-indexes proof-result)))
    (proof-challenge-octets
     (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
           (nth 0 rec) (nth 1 rec) domain (nth 2 rec))
     disclosed-scalars disclosed-indexes commitments commitment-indexes ph)))

(local
 (defthm ep-cd7-success-challenge-check
   (implies (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                    message-types message-disclosures)
                   :valid)
            (and (cd7-verify-checks pk proof header ph disclosed-messages commitments
                                    message-types message-disclosures)
                 (equal (nth 10 (octets-to-proof proof))
                        (mm-hash-to-scalar
                         (ep-cd7-proof-challenge-preimage pk proof header ph disclosed-messages commitments
                                                          message-types message-disclosures)
                         (cd7-proof-dst *mm-api-id*)))))
   :rule-classes nil
   :hints (("Goal" :use cd7-proof-verify-accepts
            :in-theory (union-theories (theory 'minimal-theory) '(ep-cd7-proof-challenge-preimage))))))

;; Use the exact source proof-challenge call of the accepted selected raw BBS
;; proof. In particular PH is the original request's presentation header.
(defthm ep-verified-socket-cd7-challenge-check
  (let* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ip (nth k issuers))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip))
         (proof (a7-pc-bbs-proof pc)))
    (implies (not (mm-failp accepted))
             (and (cd7-verify-checks (a7-ip-pk ip) proof (a7-credential-header ip)
                                     (a7-presentation-header request) (a7-pc-disclosed pc)
                                     (a7-pc-commitments pc) (a7-schema-message-types schema)
                                     (a7-disclosure-states request k schema))
                  (equal (nth 10 (octets-to-proof proof))
                         (mm-hash-to-scalar
                          (ep-cd7-proof-challenge-preimage
                           (a7-ip-pk ip) proof (a7-credential-header ip) (a7-presentation-header request)
                           (a7-pc-disclosed pc) (a7-pc-commitments pc)
                           (a7-schema-message-types schema) (a7-disclosure-states request k schema))
                          (cd7-proof-dst *mm-api-id*))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-cd7-proof-verify
                 (:instance ep-cd7-success-challenge-check
                            (pk (a7-ip-pk (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers)))
                            (proof (a7-pc-bbs-proof
                                    (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                         (nth 0 (a7-parse-presentation presentation issuers request)))))
                            (header (a7-credential-header
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers)))
                            (ph (a7-presentation-header request))
                            (disclosed-messages
                             (a7-pc-disclosed (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                                   (nth 0 (a7-parse-presentation presentation issuers request)))))
                            (commitments
                             (a7-pc-commitments (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                                     (nth 0 (a7-parse-presentation presentation issuers request)))))
                            (message-types
                             (a7-schema-message-types
                              (a7-ip-schema (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))))
                            (message-disclosures
                             (a7-disclosure-states request (a7-pe-credential (nth p (a7-req-plugins request)))
                              (a7-ip-schema (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))))))
           :in-theory (theory 'minimal-theory))))

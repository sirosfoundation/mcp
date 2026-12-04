; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-link")

(local
 (defthm ep-single-selected-bbs-success
   (let ((schema (a7-ip-schema ip)))
     (implies (not (mm-failp (a7-verify-bbs-proofs k (list ip) (list pc) request ph)))
              (equal (cd7-proof-verify (a7-ip-pk ip) (a7-pc-bbs-proof pc)
                                       (a7-credential-header ip) ph
                                       (a7-pc-disclosed pc) (a7-pc-commitments pc)
                                       (a7-schema-message-types schema)
                                       (a7-disclosure-states request k schema))
                     :valid)))
   :rule-classes nil
   :hints (("Goal"
            :do-not-induct t
            :in-theory (union-theories (theory 'minimal-theory)
                                      '(a7-verify-bbs-proofs mm-failp endp
                                        acl2::car-cons acl2::cdr-cons))))))

;; The singleton selected BBS check calls the actual CD7 verifier on the
;; original issuer, proof, header, disclosed fields, and ordered commitments.
(defthm ep-verified-socket-cd7-proof-verify
  (let* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ip (nth k issuers))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip)))
    (implies (not (mm-failp accepted))
             (equal (cd7-proof-verify (a7-ip-pk ip) (a7-pc-bbs-proof pc)
                                      (a7-credential-header ip) (a7-presentation-header request)
                                      (a7-pc-disclosed pc) (a7-pc-commitments pc)
                                      (a7-schema-message-types schema)
                                      (a7-disclosure-states request k schema))
                    :valid)))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-link-check
                 (:instance ep-single-selected-bbs-success
                            (k (a7-pe-credential (nth p (a7-req-plugins request))))
                            (ip (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))
                            (pc (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                     (nth 0 (a7-parse-presentation presentation issuers request))))
                            (ph (a7-presentation-header request))))
           :in-theory (theory 'minimal-theory))))

(local
 (defthm ep-cd7-success-pairing-check
   (let ((pr (octets-to-proof proof)))
     (implies (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                      message-types message-disclosures)
                     :valid)
              (and (not (eq pr :invalid))
                   (not (eq (mm-octets-to-pubkey pk) :invalid))
                   (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-octets-to-pubkey pk)))))
   :rule-classes nil
   :hints (("Goal" :use cd7-proof-verify-accepts
            :in-theory (union-theories (theory 'minimal-theory) '(cd7-verify-checks))))))

;; Expose the real pairing product on the exact accepted raw proof and key.
(defthm ep-verified-socket-cd7-pairing-check
  (let* ((accepted (ep-verify-socket-presentation registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (pk (a7-ip-pk (nth k issuers)))
         (proof (a7-pc-bbs-proof (nth k (nth 0 parsed))))
         (pr (octets-to-proof proof))
         (key (mm-octets-to-pubkey pk)))
    (implies (not (mm-failp accepted))
             (and (not (eq pr :invalid))
                  (not (eq key :invalid))
                  (equal (mm-gt-mul (mm-pairing (nth 0 pr) key)
                                    (mm-pairing (nth 1 pr) (mm-g2-neg (mm-g2-bp2))))
                         (mm-gt-identity)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verified-socket-cd7-proof-verify
                 (:instance ep-cd7-success-pairing-check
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
           :in-theory (union-theories (theory 'minimal-theory) '(cd7-pairing-ok)))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-bbs-numeric")

(defun ep-domain-source-generator-octets (points)
  (if (endp points)
      nil
    (append (mm-point-to-octets-e1 (car points))
            (ep-domain-source-generator-octets (cdr points)))))

(local
 (defthm ep-domain-source-generator-serialization
   (implies (mm-in-g1 points)
            (equal (mm-serialize (mm-g1-fields points))
                   (ep-domain-source-generator-octets points)))
   :hints (("Goal" :induct (ep-domain-source-generator-octets points)
            :in-theory (e/d (mm-in-g1 mm-serialize mm-serialize-element mm-g1-fields
                             ep-domain-source-generator-octets mm-serialize-of-g1-fields)
                            ())))))

(defun ep-domain-source-payload (pk q1 hs header)
  (append pk (mm-i2osp (len hs) 8) (mm-point-to-octets-e1 q1)
          (ep-domain-source-generator-octets hs) *mm-api-id* (mm-i2osp (len header) 8) header))

(defthm ep-domain-preimage-source-payload
  (implies (and (mm-g1p q1) (mm-in-g1 hs) (<= (len hs) *u64-max*) (<= (len header) *u64-max*))
           (equal (ep-domain-preimage pk q1 hs header)
                  (list (ep-domain-source-payload pk q1 hs header))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance mm-serialize-of-g1-fields (ps hs)) ep-domain-source-generator-serialization)
                  :in-theory (e/d (ep-domain-preimage ep-domain-source-payload mm-serialize-element)
                                  (mm-i2osp mm-in-g1))
                  :expand ((:free (a b) (mm-serialize (cons a b)))
                           (:free (a b) (mm-g1-fields (cons a b)))))))

(local
 (defthm ep-registered-guards-domain-source-payload
   (ep-bbs-wire-terms
     (implies (ep-provisioned-cd7-guards sha pk proof header ph disclosed-messages commitments
                                       message-types message-disclosures)
              (equal (ep-domain-preimage pk q1 hs header)
                     (list (ep-domain-source-payload pk q1 hs header)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance cd7-create-generators-valid
                             (l (len message-disclosures)) (api-id *mm-api-id*))
                  (:instance ep-domain-preimage-source-payload
                             (q1 (ep-bbs-wire-terms q1)) (hs (ep-bbs-wire-terms hs)))
                  (:instance mm-valid-generators-car (generators (ep-bbs-wire-terms gs))
                               (l (len message-disclosures)))
                  (:instance mm-valid-generators-msg-generators (generators (ep-bbs-wire-terms gs))
                               (l (len message-disclosures)))
                  (:instance cd7-valid-generators-bound (generators (ep-bbs-wire-terms gs))
                               (l (len message-disclosures))))
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-provisioned-cd7-guards mm-slice-1 acl2::len-of-take natp
                          (:type-prescription len) nfix nth))))))

(local
 (defthm ep-registered-domain-dst-width
   (<= (len (mm-h2s-dst *mm-api-id*)) 255)
   :rule-classes nil))

(local
 (defthm ep-read-domain-word-at-source-payload
   (implies (and (equal (ep-domain-preimage pk q1 hs header) (list message))
                 (ep-public-xmd-three-replies sha message (mm-h2s-dst *mm-api-id*)))
            (equal (ep-provision-domain sha pk q1 hs header)
                   (mod (ep-numeric-fixed-expand sha message (mm-h2s-dst *mm-api-id*)) *mm-r*)))
   :rule-classes nil
   :hints (("Goal" :use (ep-registered-domain-dst-width
                          (:instance ep-public-xmd-word-is-numeric-fixed-expand
                            (msg message) (dst (mm-h2s-dst *mm-api-id*)) (modulus *mm-r*)))
                   :in-theory (union-theories (theory 'ground-zero) '(ep-provision-domain mm-failp))))))

(defthm ep-public-registered-domain-numeric
  (ep-bbs-wire-at-selected
    (ep-bbs-wire-terms
      (let* ((message (ep-domain-source-payload pk q1 hs header))
             (dst (mm-h2s-dst *mm-api-id*)))
        (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                      (natp p) (< p (len (a7-req-plugins request)))
                      (natp k) (< k (len issuers))
                      (equal (a7-pe-plugin-id entry) *a7-plugin-id-device-binding*)
                      (ep-public-xmd-three-replies sha message dst))
                 (and (equal (ep-domain-preimage pk q1 hs header) (list message))
                      (equal domain (mod (ep-numeric-fixed-expand sha message dst) *mm-r*)))))))
  :rule-classes nil
  :hints (("Goal"
           :do-not-induct t
           :use (ep-public-full-acceptance-selected-operands
                 (:instance ep-registered-guards-domain-source-payload
                   (pk (ep-bbs-wire-at-selected pk))
                   (proof (ep-bbs-wire-at-selected proof))
                   (header (ep-bbs-wire-at-selected header))
                   (ph (ep-bbs-wire-at-selected ph))
                   (disclosed-messages (ep-bbs-wire-at-selected disclosed-messages))
                   (commitments (ep-bbs-wire-at-selected commitments))
                   (message-types (ep-bbs-wire-at-selected message-types))
                   (message-disclosures (ep-bbs-wire-at-selected message-disclosures)))
                 (:instance ep-read-domain-word-at-source-payload
                   (pk (ep-bbs-wire-at-selected pk))
                   (q1 (ep-bbs-wire-at-selected (ep-bbs-wire-terms q1)))
                   (hs (ep-bbs-wire-at-selected (ep-bbs-wire-terms hs)))
                   (header (ep-bbs-wire-at-selected header))
                   (message (ep-bbs-wire-at-selected (ep-bbs-wire-terms (ep-domain-source-payload pk q1 hs header))))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-check-public-bbs-operands ep-prepare-public-bbs-operands nth-0-cons car-cons
                          (:type-prescription len))))))

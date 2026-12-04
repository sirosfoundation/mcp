; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-device-challenge-rows")

(local
 (defthm natp-challenge-of-valid-proof-tuple
   (implies (valid-proof-tuple proof) (natp (nth 10 proof)))
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                        '(valid-proof-tuple valid-scalars-of-append valid-scalars
                          canonical-scalar natp))))))

(defthm ep-accepted-public-bbs-numeric
  (ep-bbs-wire-at-selected
    (let* ((bbs (ep-prepare-public-bbs-operands sha issuers request presentation p))
           (addr (nth 3 bbs))
           (pr (octets-to-proof proof))
           (dst (cd7-proof-dst *mm-api-id*)))
      (implies (and (ep-finite-reply-table-p sha 32)
                    (ep-public-presentation-accepts sha shake registry issuers request presentation)
                    (natp p) (< p (len (a7-req-plugins request)))
                    (natp k) (< k (len issuers))
                    (equal (a7-pe-plugin-id entry) *a7-plugin-id-device-binding*))
               (and (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-octets-to-pubkey pk))
                    (equal (mod (ep-numeric-fixed-expand sha addr dst) *mm-r*) (nth 10 pr))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-full-acceptance-selected-operands
                        (:instance cd5-decode-valid (s (ep-bbs-wire-at-selected proof)))
                        (:instance natp-challenge-of-valid-proof-tuple
                          (proof (octets-to-proof (ep-bbs-wire-at-selected proof))))
                        (:instance ep-public-xmd-numeric-on-accepted-read
                          (msg (ep-selected-provisioned-challenge-payload sha issuers request presentation p))
                          (dst (cd7-proof-dst *mm-api-id*)) (modulus *mm-r*)))
                  :in-theory (union-theories (theory 'ground-zero)
                              '(ep-check-public-bbs-operands ep-prepare-public-bbs-operands
                                ep-provisioned-cd7-guards)))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-staged-domain")
(include-book "socket-public-accepted-field-checks")

;; A credential's complete projection depends on its mapped disclosed
;; values, registered domain and challenge. Use the same decoded points,
;; generator list and CD7 arithmetic in both evaluations.
(defthm ep-selected-bbs-fields-on-agreeing-cells
  (ep-bbs-wire-at-selected
   (implies (ep-read-cells-agree-p (ep-public-bbs-at-keys sha issuers request parsed ph k) sha other)
            (equal (ep-public-selected-bbs-fields other issuers request presentation p)
                   (ep-public-selected-bbs-fields sha issuers request presentation p))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-bbs-credential-checks-on-agreeing-cells (pk (ep-bbs-wire-at-selected pk)) (proof (ep-bbs-wire-at-selected proof))
    (header (ep-bbs-wire-at-selected header)) (ph (a7-presentation-header request))
    (messages (ep-bbs-wire-at-selected disclosed-messages))
    (commitments (ep-bbs-wire-at-selected commitments))
    (types (ep-bbs-wire-at-selected message-types))
    (states (ep-bbs-wire-at-selected message-disclosures)))
                 (:instance ep-cd7-on-agreeing-setup-keys (pk (ep-bbs-wire-at-selected pk)) (proof (ep-bbs-wire-at-selected proof))
    (header (ep-bbs-wire-at-selected header)) (ph (a7-presentation-header request))
    (messages (ep-bbs-wire-at-selected disclosed-messages))
    (commitments (ep-bbs-wire-at-selected commitments))
    (types (ep-bbs-wire-at-selected message-types))
    (states (ep-bbs-wire-at-selected message-disclosures)))
                 (:instance ep-provision-scalars-on-agreeing-cells
                   (messages (ep-bbs-wire-at-selected disclosed-messages))
                   (types (ep-bbs-wire-at-selected (ep-bbs-wire-terms (mm-select message-types di)))))
                 (:instance ep-provision-domain-on-agreeing-cells
                   (pk (ep-bbs-wire-at-selected pk)) (header (ep-bbs-wire-at-selected header))
                   (q1 (ep-bbs-wire-at-selected (ep-bbs-wire-terms q1)))
                   (hs (ep-bbs-wire-at-selected (ep-bbs-wire-terms hs)))))
           :in-theory (union-theories (theory 'minimal-theory)
                       '(ep-public-selected-bbs-fields ep-prepare-public-bbs-operands ep-public-bbs-at-keys
                         ep-public-bbs-credential-keys ep-credential-setup-keys ep-read-cells-agree-append
                         ep-selected-provisioned-challenge-payload commutativity-of-+)))))

(local (defthm ep-select-agreeing-credential
  (implies (and (natp k) (< k (nfix n))
                (ep-read-cells-agree-p (ep-public-all-bbs-keys sha issuers request parsed ph n) sha other))
           (ep-read-cells-agree-p (ep-public-bbs-at-keys sha issuers request parsed ph k) sha other))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-all-bbs-keys sha issuers request parsed ph n)
                  :in-theory (e/d (ep-public-all-bbs-keys ep-read-cells-agree-append)
                                  (ep-public-bbs-at-keys ep-read-cells-agree-p))))))

(defthm ep-staged-bbs-fields-exact
  (let* ((stage (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))
         (original (ep-public-accepted-fields sha shake registry issuers request presentation p)))
    (implies (consp stage)
             (equal (ep-accepted-field :bbs stage) (ep-accepted-field :bbs original))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-staged-full-verifier-exact-result ep-public-accepted-fields-result ep-public-full-reader-result
                 ep-acquired-full-verifier-tables-agree
                 (:instance ep-select-agreeing-credential (k (ep-bbs-wire-at-selected k))
                   (n (len issuers)) (parsed (a7-parse-presentation presentation issuers request))
                   (ph (a7-presentation-header request))
                   (other (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p))))
                 (:instance ep-selected-bbs-fields-on-agreeing-cells
                   (other (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))))
           :in-theory (union-theories (theory 'minimal-theory)
                    '(ep-staged-full-verifier-fields ep-public-full-reader-support ep-read-support-agrees-append
                      ep-read-support-agrees-p ep-read-cells-agree-append ep-public-device-slot-registered-p
                      ep-public-accepted-fields ep-accepted-field (:definition assoc-equal) ep-accepted-fields-result
                      consp car-cons cdr-cons (:executable-counterpart equal) nfix (:type-prescription len))))))

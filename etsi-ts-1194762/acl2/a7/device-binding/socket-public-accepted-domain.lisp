; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-accepted-fields")
(include-book "socket-public-reader-machine")
(include-book "socket-public-bbs-domain-origin")
(local (include-book "kestrel/lists-light/subsetp-equal" :dir :system))

(local
 (defthm ep-recorded-selected-domain-address
   (ep-bbs-wire-at-selected
    (ep-bbs-wire-terms
     (implies (and (ep-public-device-slot-registered-p issuers request p)
                   (ep-public-presentation-accepts sha shake registry issuers request presentation))
              (equal (ep-domain-preimage pk q1 hs header)
                     (list (ep-domain-source-payload pk q1 hs header))))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-public-full-acceptance-selected-operands
                  (:instance ep-registered-guards-domain-source-payload
                    (pk (ep-bbs-wire-at-selected pk))
                    (proof (ep-bbs-wire-at-selected proof))
                    (header (ep-bbs-wire-at-selected header))
                    (ph (ep-bbs-wire-at-selected ph))
                    (disclosed-messages (ep-bbs-wire-at-selected disclosed-messages))
                    (commitments (ep-bbs-wire-at-selected commitments))
                    (message-types (ep-bbs-wire-at-selected message-types))
                    (message-disclosures (ep-bbs-wire-at-selected message-disclosures))))
            :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-public-device-slot-registered-p ep-check-public-bbs-operands
                           ep-prepare-public-bbs-operands nth-0-cons car-cons))))))

(local
 (defthm ep-full-bbs-support-includes-selected
   (implies (and (natp k) (< k (nfix n)))
            (subsetp-equal (ep-public-bbs-at-keys sha issuers request parsed ph k)
                           (ep-public-all-bbs-keys sha issuers request parsed ph n)))
   :rule-classes nil
   :hints (("Goal"
            :induct (ep-public-all-bbs-keys sha issuers request parsed ph n)
            :in-theory (e/d (ep-public-all-bbs-keys) (ep-public-bbs-at-keys))))))

(local
 (defthm ep-full-support-includes-selected-bbs
   (let ((parsed (a7-parse-presentation presentation issuers request)))
     (implies (and (natp k) (< k (len issuers)))
              (subsetp-equal
               (ep-public-bbs-at-keys sha issuers request parsed (a7-presentation-header request) k)
               (car (ep-public-full-reader-support sha shake issuers request presentation p)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-full-bbs-support-includes-selected
                   (parsed (a7-parse-presentation presentation issuers request))
                   (ph (a7-presentation-header request)) (n (len issuers))))
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-public-full-reader-support ep-append-read-support
                           acl2::subsetp-equal-of-append-2-1 acl2::subsetp-equal-of-append-2-2
                           (:type-prescription len) nfix))))))

(local
 (defthm ep-selected-support-includes-domain-xmd
   (ep-bbs-wire-at-selected
    (ep-bbs-wire-terms
     (let ((address (ep-domain-preimage pk q1 hs header)))
       (implies (not (mm-failp address))
                (subsetp-equal
                 (ep-read-only-xmd-trace sha (car address) (mm-h2s-dst *mm-api-id*))
                 (ep-public-bbs-at-keys sha issuers request parsed ph k))))))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-public-bbs-at-keys ep-public-bbs-credential-keys ep-credential-setup-keys
                           ep-credential-domain-keys acl2::subsetp-equal-self
                           acl2::subsetp-equal-of-append-2-1 acl2::subsetp-equal-of-append-2-2))))))

(local
 (defthm ep-accepted-field-domain-trace-in-full-support
   (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
          (bbs (ep-accepted-field :bbs record)))
     (implies (consp record)
              (subsetp-equal
               (ep-read-only-xmd-trace sha (ep-accepted-field :domain-address bbs) (mm-h2s-dst *mm-api-id*))
               (car (ep-public-full-reader-support sha shake issuers request presentation p)))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-public-full-reader-result ep-recorded-selected-domain-address ep-selected-support-includes-domain-xmd
                  (:instance ep-full-support-includes-selected-bbs
                    (k (ep-bbs-wire-at-selected k))))
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-public-device-slot-registered-p ep-public-accepted-fields ep-public-selected-bbs-fields
                           ep-accepted-field (:definition assoc-equal) mm-failp
                           acl2::subsetp-equal-transitive-alt))))))

(local
 (defthm ep-source-present-cell-has-typed-reply
   (let ((cell (assoc-equal input sha)))
     (implies (and (ep-finite-reply-table-p sha 32) (member-equal input (strip-cars sha)))
              (and (consp cell) (mm-octetsp (cdr cell)) (equal (len (cdr cell)) 32))))
   :hints (("Goal" :induct (ep-finite-reply-table-p sha 32)
                   :in-theory (e/d (ep-finite-reply-table-p assoc-equal) (mm-octetsp))))))

(local
 (defthm ep-source-xmd-ready-from-trace
   (implies (and (<= (len dst) 255) (ep-finite-reply-table-p sha 32)
                 (subsetp-equal (ep-read-only-xmd-trace sha msg dst) (strip-cars sha)))
            (ep-public-xmd-three-replies sha msg dst))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (e/d (ep-read-only-xmd-trace ep-public-xmd-three-replies ep-read-only-sha256
                             subsetp-equal mm-failp)
                           (ep-finite-reply-table-p assoc-equal strip-cars mm-octetsp
                            ep-xmd-b0-input ep-xmd-block-input mm-strxor))))))

(local
 (defthm ep-registered-issuer-domain-dst-width
   (<= (len (mm-h2s-dst *mm-api-id*)) 255)
   :rule-classes nil))

;; Completeness is only required over these original adaptive support keys.
;; The digest replies may be any well-typed public-table values.
(defthm ep-public-accepted-field-bbs-domain
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (domain-input (ep-accepted-field :domain-address bbs))
         (dst (mm-h2s-dst *mm-api-id*)))
    (implies (and (consp record) (ep-finite-reply-table-p sha 32)
                  (subsetp-equal (car (ep-public-full-reader-support sha shake issuers request presentation p))
                                 (strip-cars sha)))
             (and (ep-public-xmd-three-replies sha domain-input dst)
                  (equal domain-input
                         (ep-domain-source-payload (ep-accepted-field :issuer-wire bbs)
                           (ep-accepted-field :signature-q1 bbs) (ep-accepted-field :signature-h bbs)
                           (ep-accepted-field :header bbs)))
                  (equal (ep-accepted-field :domain bbs)
                         (mod (ep-numeric-fixed-expand sha domain-input dst) *mm-r*)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-full-reader-result ep-recorded-selected-domain-address ep-public-registered-domain-numeric
                 ep-accepted-field-domain-trace-in-full-support ep-registered-issuer-domain-dst-width
                 (:instance ep-source-xmd-ready-from-trace
                   (msg (ep-accepted-field :domain-address
                          (ep-accepted-field :bbs
                            (ep-public-accepted-fields sha shake registry issuers request presentation p))))
                   (dst (mm-h2s-dst *mm-api-id*))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p ep-public-accepted-fields ep-public-selected-bbs-fields
                          ep-accepted-field (:definition assoc-equal) acl2::subsetp-equal-transitive-alt)))))

(local
 (defthm ep-present-source-cell-key
   (implies (ep-read-cell key table)
            (member-equal key (strip-cars table)))
   :hints (("Goal" :induct (assoc-equal key table)
                   :in-theory (enable ep-read-cell)))))

(local
 (defthm ep-no-missing-source-keys
   (implies (not (ep-source-missing-keys keys table))
            (subsetp-equal keys (strip-cars table)))
   :hints (("Goal" :induct (ep-source-missing-keys keys table)
                   :in-theory (e/d (ep-source-missing-keys subsetp-equal)
                                   (ep-read-cell))))))

;; At a successful machine step there is no separate BBS-domain read
;; requirement on the caller. The replies come from the completed memo.
(defthm ep-public-full-reader-step-accepted-domain
  (let* ((step (ep-public-full-reader-step sha shake registry issuers request presentation p))
         (record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (input (ep-accepted-field :domain-address bbs))
         (dst (mm-h2s-dst *mm-api-id*)))
    (implies (and (equal step (list :done (list target))) (ep-finite-reply-table-p sha 32))
             (and (equal (ep-accepted-field :target record) target)
                  (ep-public-xmd-three-replies sha input dst)
                  (equal input
                         (ep-domain-source-payload (ep-accepted-field :issuer-wire bbs)
                           (ep-accepted-field :signature-q1 bbs) (ep-accepted-field :signature-h bbs)
                           (ep-accepted-field :header bbs)))
                  (equal (ep-accepted-field :domain bbs)
                         (mod (ep-numeric-fixed-expand sha input dst) *mm-r*)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-target ep-public-accepted-field-bbs-domain
                 (:instance ep-no-missing-source-keys
                   (keys (car (ep-public-full-reader-support sha shake issuers request presentation p)))
                   (table sha)))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-full-reader-step car-cons cdr-cons (:executable-counterpart equal))))))

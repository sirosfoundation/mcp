; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-staged-full-reader")
(include-book "socket-public-accepted-domain")

(local (defthm ep-matching-cells-at-member
  (implies (and (ep-read-cells-agree-p keys table other) (member-equal key keys))
           (equal (ep-read-cell key other) (ep-read-cell key table)))
  :hints (("Goal" :induct (ep-read-cells-agree-p keys table other)
                  :in-theory (e/d (ep-read-cells-agree-p member-equal) (ep-read-cell))))))

(local (defthm ep-matching-cells-on-subset
  (implies (and (ep-read-cells-agree-p keys table other) (subsetp-equal sub keys))
           (ep-read-cells-agree-p sub table other))
  :rule-classes nil
  :hints (("Goal" :induct (len sub)
                  :in-theory (e/d (ep-read-cells-agree-p subsetp-equal) (ep-read-cell))))))

(local (defthm ep-verdict-and-staged-records
  (let ((tables (ep-acquire-full-verifier-tables sha shake issuers request presentation p))
        (record (ep-staged-full-verifier-fields sha shake registry issuers request presentation p)))
    (implies (consp record)
             (and (consp (ep-public-accepted-fields sha shake registry issuers request presentation p))
                  (equal record (ep-public-accepted-fields (car tables) (cadr tables) registry issuers request presentation p)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-staged-full-verifier-exact-result ep-public-accepted-fields-result)
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-accepted-fields-result ep-staged-full-verifier-fields
                               (:executable-counterpart ep-accepted-fields-result) consp car-cons))))))

;; Domain in the exported record is computed from the original SHA table,
;; even though the full-verifier driver evaluated the source on finite
;; cached replies. The numeric specialization requires only the three
;; typed SHA replies at the registered payload.
(defthm ep-staged-domain-is-original-public-word
  (let* ((record (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (msg (ep-registered-domain-input issuers request p))
         (dst (mm-h2s-dst *mm-api-id*)))
    (implies (consp record)
             (and (equal (ep-accepted-field :domain-address bbs) msg)
                  (equal (ep-accepted-field :domain bbs) (ep-read-only-xmd-word sha msg dst *mm-r*)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-verdict-and-staged-records ep-acquired-full-verifier-tables-agree
                        ep-accepted-field-domain-original-word
                        (:instance ep-accepted-field-domain-original-word
                          (sha (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
                          (shake (cadr (ep-acquire-full-verifier-tables sha shake issuers request presentation p))))
                        (:instance ep-matching-cells-on-subset
                          (keys (car (ep-public-full-reader-support sha shake issuers request presentation p)))
                          (sub (ep-read-only-xmd-trace sha (ep-registered-domain-input issuers request p)
                                                     (mm-h2s-dst *mm-api-id*)))
                          (table sha) (other (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p))))
                        (:instance ep-read-only-xmd-trace-agrees
                          (msg (ep-registered-domain-input issuers request p))
                          (dst (mm-h2s-dst *mm-api-id*))
                          (other (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))))
                  :in-theory (union-theories (theory 'minimal-theory) '(ep-read-support-agrees-p ep-read-only-xmd-word)))))

(local (defthm ep-staged-domain-dst-width
  (<= (len (mm-h2s-dst *mm-api-id*)) 255)
  :rule-classes nil))

(defthm ep-staged-domain-is-original-public-scalar
  (let* ((record (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (msg (ep-registered-domain-input issuers request p))
         (dst (mm-h2s-dst *mm-api-id*)))
    (implies (and (consp record) (ep-public-xmd-three-replies sha msg dst))
             (equal (ep-accepted-field :domain bbs) (mod (ep-numeric-fixed-expand sha msg dst) *mm-r*))))
  :rule-classes nil
  :hints (("Goal" :use (ep-staged-domain-is-original-public-word ep-staged-domain-dst-width
                        (:instance ep-public-xmd-word-is-numeric-fixed-expand
                          (msg (ep-registered-domain-input issuers request p))
                          (dst (mm-h2s-dst *mm-api-id*)) (modulus *mm-r*)))
                  :in-theory (union-theories (theory 'minimal-theory) '((:executable-counterpart posp))))))

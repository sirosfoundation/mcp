; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-staged-bbs")

(local (defthm ep-staged-empty-cache
  (ep-source-snapshot-consistent-p nil source)
  :hints (("Goal" :in-theory (enable ep-source-snapshot-consistent-p)))))

(local (defthm ep-staged-physical-caches-consistent
  (let ((tables (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
    (and (ep-source-snapshot-consistent-p (car tables) sha)
         (ep-source-snapshot-consistent-p (cadr tables) shake)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-source-drive-credentials-ready (cache nil)
                          (parsed (a7-parse-presentation presentation issuers request)) (ph (a7-presentation-header request))))
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-acquire-full-verifier-tables ep-staged-verifier-tables
                               ep-source-load-keys-consistent ep-source-consistent-retained-cells
                               ep-staged-empty-cache car-cons cdr-cons))))))

;; Successfully fetched bytes in either snapshot are original public replies.
(local (defthm ep-nonfailed-source-sha-from-cache
  (implies (and (ep-source-snapshot-consistent-p cache source) (not (mm-failp (ep-read-only-sha256 cache key))))
           (equal (ep-read-only-sha256 source key) (ep-read-only-sha256 cache key)))
  :rule-classes nil
  :hints (("Goal" :use ep-source-known-cell-agrees
                  :in-theory (union-theories (theory 'ground-zero) '(ep-read-cell ep-read-only-sha256 mm-failp))))))

(local (defthm ep-nonfailed-source-shake-from-cache
  (implies (and (ep-source-snapshot-consistent-p cache source) (not (mm-failp (ep-read-only-shake256-16 cache key))))
           (equal (ep-read-only-shake256-16 source key) (ep-read-only-shake256-16 cache key)))
  :rule-classes nil
  :hints (("Goal" :use ep-source-known-cell-agrees
                  :in-theory (union-theories (theory 'ground-zero) '(ep-read-cell ep-read-only-shake256-16 mm-failp))))))

(local (defthm ep-nonfailed-observation-from-caches
  (implies (and (ep-source-snapshot-consistent-p cache sha) (ep-source-snapshot-consistent-p xof shake)
                (not (mm-failp (ep-read-only-device-observation cache xof key))))
           (equal (ep-read-only-device-observation sha shake key) (ep-read-only-device-observation cache xof key)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-nonfailed-source-sha-from-cache (source sha) (key (nth 0 key)))
                         (:instance ep-nonfailed-source-sha-from-cache (source sha)
                           (key (ep-root-input-with-digest (ep-read-only-sha256 cache (nth 0 key))
                                 (nth 1 key) (nth 2 key) (nth 3 key) (nth 4 key) (nth 5 key))))
                         (:instance ep-nonfailed-source-shake-from-cache (cache xof) (source shake)
                           (key (cadr (ep-derivation-address :sm-bits
                                    (ep-read-only-sha256 cache (ep-root-input-with-digest (ep-read-only-sha256 cache (nth 0 key))
                                 (nth 1 key) (nth 2 key) (nth 3 key) (nth 4 key) (nth 5 key))) 0)))))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-read-only-device-observation ep-read-only-raw-digest ep-derivation-address
                                 mm-failp car-cons cdr-cons (:executable-counterpart equal) consp))))))

(defthm ep-staged-prepared-device-original
  (let ((tables (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
    (equal (ep-prepare-public-device-operands (car tables) (cadr tables) issuers request presentation p)
           (ep-prepare-public-device-operands sha shake issuers request presentation p)))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-acquired-full-verifier-tables-agree
                 (:instance ep-public-envelope-on-agreeing-disclosure-cells
                   (parsed (a7-parse-presentation presentation issuers request))
                   (other (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p))))
                 (:instance ep-prepare-public-device-operands-on-agreeing-plugin-cells
                   (other-sha (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
                   (other-shake (cadr (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))))
           :in-theory (union-theories (theory 'minimal-theory)
                      '(ep-public-full-reader-support ep-read-support-agrees-append ep-read-support-agrees-p
                        ep-read-cells-agree-append car-cons cdr-cons)))))

(local (defthm ep-staged-eph-projection-under-observation
  (let* ((proof (nth 0 (nth 3 device))) (target (nth 2 (nth 3 device)))
         (key (ep-logical-device-address target proof)))
    (implies (equal (ep-read-only-device-observation sha shake key) (ep-read-only-device-observation other xof key))
             (equal (ep-public-selected-eph-fields sha shake request p parsed device)
                    (ep-public-selected-eph-fields other xof request p parsed device))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory) '(ep-public-selected-eph-fields))))))

(defthm ep-staged-eph-fields-exact
  (let* ((stage (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))
         (original (ep-public-accepted-fields sha shake registry issuers request presentation p)))
    (implies (consp stage)
             (and (equal (ep-accepted-field :eph stage) (ep-accepted-field :eph original))
                  (equal (ep-accepted-field :envelope stage) (ep-accepted-field :envelope original)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-staged-physical-caches-consistent ep-staged-prepared-device-original
                 ep-staged-full-verifier-exact-result ep-public-accepted-fields-result
                 (:instance ep-accepted-observation-at-original-device-key (sha (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p))) (shake (cadr (ep-acquire-full-verifier-tables sha shake issuers request presentation p))))
                 (:instance ep-nonfailed-observation-from-caches (cache (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p))) (xof (cadr (ep-acquire-full-verifier-tables sha shake issuers request presentation p)))
                   (key (let ((inputs (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))
                          (ep-logical-device-address (nth 2 inputs) (nth 0 inputs)))))
                 (:instance ep-staged-eph-projection-under-observation
                   (other (car (ep-acquire-full-verifier-tables sha shake issuers request presentation p))) (xof (cadr (ep-acquire-full-verifier-tables sha shake issuers request presentation p))) (parsed (a7-parse-presentation presentation issuers request))
                   (device (ep-prepare-public-device-operands sha shake issuers request presentation p))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-staged-full-verifier-fields ep-public-accepted-fields ep-accepted-field
                          ep-accepted-fields-result (:definition assoc-equal) consp car-cons cdr-cons
                          (:executable-counterpart equal))))))

;; The only implementation-specific columns of the exported record are
;; its cached tables. Every other field is exactly the value on the
;; original physical tables, including all typed comparison operands.
(defthm ep-staged-exported-field-original
  (let ((stage (ep-staged-full-verifier-fields sha shake registry issuers request presentation p))
        (original (ep-public-accepted-fields sha shake registry issuers request presentation p)))
    (implies (and (not (equal key :sha-cells)) (not (equal key :shake-cells)))
             (equal (ep-accepted-field key stage) (ep-accepted-field key original))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-staged-full-verifier-exact-result ep-public-accepted-fields-result ep-public-full-reader-result
                 ep-staged-eph-fields-exact ep-staged-bbs-fields-exact)
           :cases ((equal key :bbs) (equal key :eph) (equal key :envelope))
           :in-theory (union-theories (theory 'minimal-theory)
                       '(ep-staged-full-verifier-fields ep-public-accepted-fields ep-accepted-fields-result
                         ep-accepted-field (:definition assoc-equal) consp car-cons cdr-cons
                         (:executable-counterpart equal))))))

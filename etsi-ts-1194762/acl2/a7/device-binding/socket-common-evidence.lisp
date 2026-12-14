; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-bbs-wire-fields")

;; One keyword alist. The CD5 points use the portable E1 encoding,
;; while intermediate EPH operands keep their native representation.
;; Both projections originate from the same successful full-reader call.
(defun ep-common-fields (record)
  (if (consp record)
      (list (cons :format :ocmp-v1)
            (cons :target (ep-accepted-field :target record))
            (cons :presentation (ep-accepted-field :presentation record))
            (cons :nonce (ep-accepted-field :nonce record))
            (cons :context (ep-accepted-field :context record))
            (cons :envelope (ep-accepted-field :envelope record))
            (cons :credential-index (ep-accepted-field :credential-index record))
            (cons :plugin-index (ep-accepted-field :plugin-index record))
            (cons :sha-cells (ep-accepted-field :sha-cells record))
            (cons :shake-cells (ep-accepted-field :shake-cells record))
            (cons :bbs (ep-accepted-bbs-wire-fields record))
            (cons :eph (ep-accepted-field :eph record)))
    :invalid))

(defun ep-common-evidence (sha shake registry issuers request presentation p)
  (ep-common-fields
    (ep-public-accepted-fields sha shake registry issuers request presentation p)))

(defthm ep-common-fields-projections
  (let ((out (ep-common-fields record)))
    (implies (consp record)
             (and (consp out)
                  (equal (ep-accepted-field :format out) :ocmp-v1)
                  (equal (ep-accepted-field :target out) (ep-accepted-field :target record))
                  (equal (ep-accepted-field :presentation out) (ep-accepted-field :presentation record))
                  (equal (ep-accepted-field :nonce out) (ep-accepted-field :nonce record))
                  (equal (ep-accepted-field :context out) (ep-accepted-field :context record))
                  (equal (ep-accepted-field :envelope out) (ep-accepted-field :envelope record))
                  (equal (ep-accepted-field :credential-index out) (ep-accepted-field :credential-index record))
                  (equal (ep-accepted-field :plugin-index out) (ep-accepted-field :plugin-index record))
                  (equal (ep-accepted-field :sha-cells out) (ep-accepted-field :sha-cells record))
                  (equal (ep-accepted-field :shake-cells out) (ep-accepted-field :shake-cells record))
                  (equal (ep-accepted-field :bbs out) (ep-accepted-bbs-wire-fields record))
                  (equal (ep-accepted-field :eph out) (ep-accepted-field :eph record)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                       '(ep-common-fields ep-accepted-field (:definition assoc-equal)
                         consp car-cons cdr-cons (:executable-counterpart equal))))))

(defthm ep-common-evidence-result
  (equal (ep-accepted-fields-result (ep-common-evidence sha shake registry issuers request presentation p))
         (ep-public-full-reader sha shake registry issuers request presentation p))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-accepted-fields-result
                      (:instance ep-common-fields-projections
                       (record (ep-public-accepted-fields sha shake registry issuers request presentation p))))
           :cases ((consp (ep-public-accepted-fields sha shake registry issuers request presentation p)))
           :in-theory (union-theories (theory 'minimal-theory)
                      '(ep-accepted-fields-result ep-common-evidence ep-common-fields
                        ep-accepted-field (:definition assoc-equal) consp car-cons cdr-cons
                        (:executable-counterpart equal) (:executable-counterpart consp))))))

;; A rejection exports no record. Success preserves both groups of recorded
;; hash reads, and replay using the retained cells yields the same target.
(defthm ep-common-evidence-origin
  (let* ((out (ep-common-evidence sha shake registry issuers request presentation p))
         (record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (entry (nth p (a7-req-plugins request)))
         (k (a7-pe-credential entry))
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (indexes (a7-message-indexes request k schema))
         (wire (ep-accepted-field :bbs out)))
    (implies (equal (ep-public-full-reader sha shake registry issuers request presentation p) (list target))
      (and (consp out)
           (equal (ep-accepted-field :format out) :ocmp-v1)
           (equal (ep-accepted-field :target out) target)
           (equal (ep-accepted-field :presentation out) presentation)
           (equal (ep-accepted-field :nonce out) (a7-req-nonce request))
           (equal (ep-accepted-field :context out) (a7-request-context request))
           (equal (ep-accepted-field :credential-index out) k)
           (equal (ep-accepted-field :plugin-index out) p)
           (equal (ep-accepted-field :eph out) (ep-accepted-field :eph record))
           (equal (ep-accepted-field :envelope out) (ep-accepted-field :envelope record))
           (equal (ep-accepted-field :issuer-wire wire) (a7-ip-pk ip))
           (equal (ep-accepted-field :disclosure-indexes wire) (nth 1 indexes))
           (equal (ep-accepted-field :committed-indexes wire) (nth 0 indexes))
           (equal (ep-accepted-field :signed-indexes wire)
                  (a7-found-idx (a7-find-attribute schema (a7-pe-attribute entry))))
           (equal (ep-public-full-reader (ep-accepted-field :sha-cells out)
                                         (ep-accepted-field :shake-cells out)
                                         registry issuers request presentation p)
                  (list target)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-target ep-public-reader-on-accepted-fields-cells
                 ep-public-accepted-structural-fields-origin
                 ep-accepted-bbs-wire-registered-inputs
                 (:instance ep-common-fields-projections
                   (record (ep-public-accepted-fields sha shake registry issuers request presentation p))))
           :in-theory (union-theories (theory 'minimal-theory)
                       '(ep-common-evidence ep-accepted-bbs-wire-record ep-accepted-field
                         (:definition assoc-equal) consp car-cons cdr-cons (:executable-counterpart equal))))))

(defthm ep-common-evidence-invalid
  (implies (not (consp (ep-public-full-reader sha shake registry issuers request presentation p)))
           (equal (ep-common-evidence sha shake registry issuers request presentation p) :invalid))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                       '(ep-common-evidence ep-common-fields ep-public-accepted-fields
                         (:executable-counterpart consp))))))

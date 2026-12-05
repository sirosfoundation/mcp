; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-public-accepted-structural-rows")

(defun ep-bbs-e1-wire-words (points)
  (if (endp points) nil
    (cons (mm-point-to-octets-e1 (car points)) (ep-bbs-e1-wire-words (cdr points)))))

(defun ep-bbs-e1-source-points (words)
  (if (endp words) nil
    (cons (mm-octets-to-point-e1 (car words)) (ep-bbs-e1-source-points (cdr words)))))

;; Keep all eleven CD5 fields in their existing order. The three leading
;; points and the commitment vector cross the declared E1 codec boundary.
(defun ep-cd5-wire-columns (proof)
  (list (mm-point-to-octets-e1 (nth 0 proof))
        (mm-point-to-octets-e1 (nth 1 proof))
        (mm-point-to-octets-e1 (nth 2 proof))
        (nth 3 proof) (nth 4 proof) (nth 5 proof) (nth 6 proof) (nth 7 proof)
        (ep-bbs-e1-wire-words (nth 8 proof)) (nth 9 proof) (nth 10 proof)))

(defun ep-cd5-source-from-wire-columns (columns)
  (list (mm-octets-to-point-e1 (nth 0 columns))
        (mm-octets-to-point-e1 (nth 1 columns))
        (mm-octets-to-point-e1 (nth 2 columns))
        (nth 3 columns) (nth 4 columns) (nth 5 columns) (nth 6 columns) (nth 7 columns)
        (ep-bbs-e1-source-points (nth 8 columns)) (nth 9 columns) (nth 10 columns)))

(local
 (defthm ep-bbs-e1-wire-words-inverse
   (implies (and (true-listp points) (in-g1 points))
            (equal (ep-bbs-e1-source-points (ep-bbs-e1-wire-words points)) points))
   :hints (("Goal" :induct (ep-bbs-e1-wire-words points)
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-bbs-e1-source-points ep-bbs-e1-wire-words in-g1 true-listp curve-g1-decode-encode))))))

(local
 (defthm ep-cd5-list-of-eleven-fields
   (implies (and (true-listp proof) (equal (len proof) 11))
            (equal (list (nth 0 proof) (nth 1 proof) (nth 2 proof) (nth 3 proof) (nth 4 proof)
                         (nth 5 proof) (nth 6 proof) (nth 7 proof) (nth 8 proof) (nth 9 proof) (nth 10 proof))
                   proof))
   :rule-classes nil
   :hints (("Goal" :expand ((nth 0 proof) (nth 1 proof) (nth 2 proof) (nth 3 proof) (nth 4 proof) (nth 5 proof) (nth 6 proof) (nth 7 proof) (nth 8 proof) (nth 9 proof) (nth 10 proof)
                            (len proof) (len (cdr proof)) (len (cdr (cdr proof))) (len (cdr (cdr (cdr proof)))) (len (cdr (cdr (cdr (cdr proof))))) (len (cdr (cdr (cdr (cdr (cdr proof)))))) (len (cdr (cdr (cdr (cdr (cdr (cdr proof))))))) (len (cdr (cdr (cdr (cdr (cdr (cdr (cdr proof)))))))) (len (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr proof))))))))) (len (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr proof)))))))))) (len (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr proof))))))))))))))))

(defthm ep-cd5-wire-columns-inverse
  (implies (valid-proof-tuple proof)
           (equal (ep-cd5-source-from-wire-columns (ep-cd5-wire-columns proof)) proof))
  :rule-classes nil
  :hints (("Goal" :use ep-cd5-list-of-eleven-fields
           :in-theory (union-theories (theory 'ground-zero)
               '(ep-cd5-source-from-wire-columns ep-cd5-wire-columns valid-proof-tuple
                 ep-bbs-e1-wire-words-inverse in-g1 curve-g1-decode-encode nth-0-cons nth-add1
                 (:executable-counterpart binary-+) (:executable-counterpart nth))))))

(defun ep-bbs-flatten-wire-words (words)
  (if (endp words) nil
    (append (car words) (ep-bbs-flatten-wire-words (cdr words)))))

(defun ep-cd5-wire-columns-frame (columns)
  (append (i2osp (nth 7 columns) 8)
          (ep-bbs-flatten-wire-words (ep-cd5-source-first columns))
          (serialize (typed :scalar (ep-cd5-source-responses columns)))
          (ep-bbs-flatten-wire-words (nth 8 columns))
          (serialize (typed :scalar (ep-cd5-source-openings columns)))))

(local
 (defthm ep-bbs-e1-wire-words-frame
   (implies (in-g1 points)
            (equal (ep-bbs-flatten-wire-words (ep-bbs-e1-wire-words points)) (serialize (typed :g1 points))))
   :hints (("Goal" :induct (ep-bbs-e1-wire-words points)
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-bbs-flatten-wire-words ep-bbs-e1-wire-words serialize typed serialize-element
                          in-g1 mm-octetsp-of-point-to-octets-e1))))))

(local
 (defthm ep-cd5-wire-three-e1-frame
   (implies (and (mm-g1p a) (mm-g1p b) (mm-g1p c))
            (equal (ep-bbs-flatten-wire-words (list (mm-point-to-octets-e1 a) (mm-point-to-octets-e1 b)
                                                    (mm-point-to-octets-e1 c)))
                   (serialize (typed :g1 (list a b c)))))
   :hints (("Goal" :use (:instance ep-bbs-e1-wire-words-frame (points (list a b c)))
            :in-theory (union-theories (theory 'ground-zero) '(in-g1 ep-bbs-e1-wire-words))))))

(defthm ep-cd5-wire-columns-frame-of-source
  (implies (valid-proof-tuple proof)
           (equal (ep-cd5-wire-columns-frame (ep-cd5-wire-columns proof)) (ep-cd5-source-frame proof)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                        '(ep-cd5-wire-columns-frame ep-cd5-wire-columns ep-cd5-source-frame
                          ep-cd5-wire-three-e1-frame ep-cd5-source-responses ep-cd5-source-openings
                          ep-bbs-e1-wire-words-frame valid-proof-tuple in-g1 ep-cd5-source-first
                          nth-0-cons nth-add1 (:executable-counterpart binary-+) (:executable-counterpart nth))))))

;; Portable :bbs fields of the exact accepted record. The selected EPH
;; view supplies its signed positions, and its commitment points are still
;; identified with the corresponding original CD5 commitments.
(defun ep-accepted-bbs-wire-fields (record)
  (let* ((bbs (ep-accepted-field :bbs record))
         (eph (ep-accepted-field :eph record))
         (proof (ep-accepted-field :proof bbs)))
    (list (cons :issuer-wire (ep-accepted-field :issuer-wire bbs))
          (cons :header (ep-accepted-field :header bbs))
          (cons :presentation-header (ep-accepted-field :presentation-header bbs))
          (cons :proof-wire (ep-accepted-field :proof-wire bbs))
          (cons :proof (ep-cd5-wire-columns proof))
          (cons :signature-p1 (mm-point-to-octets-e1 (ep-accepted-field :signature-p1 bbs)))
          (cons :signature-q1 (mm-point-to-octets-e1 (ep-accepted-field :signature-q1 bbs)))
          (cons :signature-h (ep-bbs-e1-wire-words (ep-accepted-field :signature-h bbs)))
          (cons :commitment-generators (ep-bbs-e1-wire-words (ep-accepted-field :commitment-generators bbs)))
          (cons :disclosure-indexes (ep-accepted-field :disclosure-indexes bbs))
          (cons :committed-indexes (ep-accepted-field :committed-indexes bbs))
          (cons :signed-indexes (a7-cv-indexes (ep-accepted-field :view eph)))
          (cons :disclosures (ep-accepted-field :disclosures bbs))
          (cons :outer-commitments (ep-bbs-e1-wire-words (ep-accepted-field :outer-commitments bbs)))
          (cons :domain (ep-accepted-field :domain bbs))
          (cons :domain-address (ep-accepted-field :domain-address bbs))
          (cons :challenge-address (ep-accepted-field :challenge-address bbs))
          (cons :challenge (ep-accepted-field :challenge bbs)))))

(defun ep-accepted-bbs-wire-record (record)
  (if (consp record)
      (list (cons :target (ep-accepted-field :target record))
            (cons :credential-index (ep-accepted-field :credential-index record))
            (cons :plugin-index (ep-accepted-field :plugin-index record))
            (cons :bbs (ep-accepted-bbs-wire-fields record)))
    :invalid))

(defthm ep-accepted-bbs-wire-record-target
  (implies (consp record)
           (equal (ep-accepted-field :target (ep-accepted-bbs-wire-record record))
                  (ep-accepted-field :target record)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-accepted-bbs-wire-record ep-accepted-field (:definition assoc-equal)
                          car-cons cdr-cons (:executable-counterpart equal))))))

(defthm ep-accepted-bbs-wire-proof-origin
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (source (ep-accepted-field :bbs record))
         (wire (ep-accepted-field :bbs (ep-accepted-bbs-wire-record record)))
         (proof (ep-accepted-field :proof source))
         (raw (ep-accepted-field :proof-wire source)))
    (implies (and (consp record) (mm-octetsp presentation))
             (and (equal (ep-cd5-source-from-wire-columns (ep-accepted-field :proof wire)) proof)
                  (equal (ep-cd5-wire-columns-frame (ep-accepted-field :proof wire)) raw)
                  (equal (ep-accepted-field :proof-wire wire) raw)
                  (equal (ep-accepted-field :challenge-address wire) (ep-accepted-field :challenge-address source))
                  (equal (ep-accepted-field :challenge wire) (ep-accepted-field :challenge source)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-accepted-structural-fields-origin ep-public-accepted-selected-wire-origin
                        (:instance ep-public-accepted-cd5-source-words
                                   (k (ep-accepted-field :credential-index
                                       (ep-public-accepted-fields sha shake registry issuers request presentation p))))
                        (:instance cd5-decode-valid
                                   (s (ep-accepted-field :proof-wire (ep-accepted-field :bbs
                                         (ep-public-accepted-fields sha shake registry issuers request presentation p)))))
                        (:instance ep-cd5-wire-columns-inverse
                                   (proof (ep-accepted-field :proof (ep-accepted-field :bbs
                                             (ep-public-accepted-fields sha shake registry issuers request presentation p)))))
                        (:instance ep-cd5-wire-columns-frame-of-source
                                   (proof (ep-accepted-field :proof (ep-accepted-field :bbs
                                             (ep-public-accepted-fields sha shake registry issuers request presentation p))))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-accepted-bbs-wire-record ep-accepted-bbs-wire-fields ep-accepted-field
                          (:definition assoc-equal) car-cons cdr-cons (:executable-counterpart equal))))))

(local
 (defthm ep-bbs-wire-view-indexes-of-row
   (implies (equal view (list k attr signed commitments))
            (equal (a7-cv-indexes view) signed))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                        '(a7-cv-indexes nth-0-cons nth-add1 (:executable-counterpart binary-+)
                          (:executable-counterpart nth)))))))

(defmacro ep-bbs-wire-signed-terms (body)
  `(let* ((entry (nth p (a7-req-plugins request)))
          (k (a7-pe-credential entry))
          (schema (a7-ip-schema (nth k issuers)))
          (found (a7-find-attribute schema (a7-pe-attribute entry)))
          (signed (a7-found-idx found))
          (parsed (a7-parse-presentation presentation issuers request))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (view (nth p (nth 1 (ep-public-verifier-statements sha issuers request parsed)))))
     (declare (ignorable view k found signed parsed c-idx))
     ,body))

(defthm ep-accepted-bbs-wire-registered-inputs
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (wire (ep-accepted-field :bbs (ep-accepted-bbs-wire-record record)))
         (entry (nth p (a7-req-plugins request)))
         (k (a7-pe-credential entry)) (ip (nth k issuers)) (schema (a7-ip-schema ip))
         (signed (a7-found-idx (a7-find-attribute schema (a7-pe-attribute entry))))
         (indexes (a7-message-indexes request k schema)))
    (implies (consp record)
             (and (equal (ep-accepted-field :issuer-wire wire) (a7-ip-pk ip))
                  (equal (ep-accepted-field :disclosure-indexes wire) (nth 1 indexes))
                  (equal (ep-accepted-field :committed-indexes wire) (nth 0 indexes))
                  (equal (ep-accepted-field :signed-indexes wire) signed)
                  (subsetp-equal signed (ep-accepted-field :committed-indexes wire)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-accepted-structural-fields-origin ep-public-accepted-selected-wire-origin
                        ep-public-accepted-selected-bbs-disclosure-origin ep-public-accepted-envelope-and-view-origin
                        ep-public-accepted-plugin-layout
                        (:instance ep-bbs-wire-view-indexes-of-row
                                   (view (ep-bbs-wire-signed-terms view)) (k (ep-bbs-wire-signed-terms k))
                                   (attr (ep-bbs-wire-signed-terms (a7-found-attr found)))
                                   (signed (ep-bbs-wire-signed-terms signed))
                                   (commitments (ep-bbs-wire-signed-terms
                                                 (ev-at-positions signed c-idx
                                                   (a7-pc-commitments (nth k (nth 0 parsed)))))))
                        (:instance ep-public-accepted-original-credential-row
                                   (k (a7-pe-credential (nth p (a7-req-plugins request))))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-accepted-bbs-wire-record ep-accepted-bbs-wire-fields ep-accepted-field
                          ep-public-device-slot-registered-p (:definition assoc-equal)
                          car-cons cdr-cons nth-0-cons nth-add1 (:executable-counterpart binary-+)
                          (:executable-counterpart nth) (:executable-counterpart equal))))))

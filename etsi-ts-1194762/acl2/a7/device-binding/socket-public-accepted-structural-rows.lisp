; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-public-accepted-fields")
(include-book "socket-public-envelope-limits")
(include-book "socket-public-proof-words")
(include-book "socket-public-request-layout")
(include-book "presentation-framing")

(defun ep-source-disclosure-counts (configs)
  (if (endp configs) nil
    (cons (len (nth 3 (car configs))) (ep-source-disclosure-counts (cdr configs)))))

(defun ep-source-mapped-rows (sha credentials)
  (if (endp credentials) nil
    (cons (ep-envelope-map-octets sha (a7-pc-disclosed (car credentials)))
          (ep-source-mapped-rows sha (cdr credentials)))))

(defun ep-source-plugin-rows (entries proofs)
  (if (or (endp entries) (endp proofs)) nil
    (cons (list (a7-pe-plugin-id (car entries)) (car proofs))
          (ep-source-plugin-rows (cdr entries) (cdr proofs)))))

(defun ep-source-plugin-row-ids (rows)
  (if (endp rows) nil
    (cons (caar rows) (ep-source-plugin-row-ids (cdr rows)))))

(defun ep-source-request-plugin-ids (entries)
  (if (endp entries) nil
    (cons (a7-pe-plugin-id (car entries)) (ep-source-request-plugin-ids (cdr entries)))))

(defthm ep-source-mapped-rows-length
  (equal (len (ep-source-mapped-rows sha credentials)) (len credentials))
  :hints (("Goal" :induct (ep-source-mapped-rows sha credentials)
           :in-theory (union-theories (theory 'ground-zero) '(ep-source-mapped-rows len)))))

(defthm ep-source-mapped-row-at
  (implies (and (natp k) (< k (len credentials)))
           (equal (nth k (ep-source-mapped-rows sha credentials))
                  (ep-envelope-map-octets sha (a7-pc-disclosed (nth k credentials)))))
  :rule-classes nil
  :hints (("Goal" :induct (nth k credentials)
           :in-theory (union-theories (theory 'ground-zero) '(ep-source-mapped-rows natp len nth)))))

(defthm ep-source-plugin-rows-aligned
  (let ((rows (ep-source-plugin-rows entries proofs)))
    (implies (equal (len entries) (len proofs))
             (and (equal (len rows) (len entries))
                  (equal (ep-source-plugin-row-ids rows) (ep-source-request-plugin-ids entries)))))
  :hints (("Goal" :induct (ep-source-plugin-rows entries proofs)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-source-plugin-rows ep-source-plugin-row-ids ep-source-request-plugin-ids len)))))

(local
 (defun ep-source-plugin-row-induct (k entries proofs)
   (if (or (zp k) (endp entries)) (list entries proofs)
     (ep-source-plugin-row-induct (1- k) (cdr entries) (cdr proofs)))))

(defthm ep-source-plugin-row-at
  (implies (and (natp k) (< k (len entries)) (equal (len entries) (len proofs)))
           (equal (nth k (ep-source-plugin-rows entries proofs))
                  (list (a7-pe-plugin-id (nth k entries)) (nth k proofs))))
  :rule-classes nil
  :hints (("Goal" :induct (ep-source-plugin-row-induct k entries proofs)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-source-plugin-rows ep-source-plugin-row-induct natp len nth)))))

(local
 (defthm ep-source-disclosure-counts-of-parts
   (implies (ep-envelope-credential-parts-p configs credentials)
            (equal (ep-parsed-disclosure-counts credentials) (ep-source-disclosure-counts configs)))
   :hints (("Goal" :induct (ep-envelope-credential-parts-p configs credentials)
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-envelope-credential-parts-p ep-source-disclosure-counts
                           ep-parsed-disclosure-counts len))))))

;; The ordered lists for the full-envelope constructor come from the same
;; original parse, request, registered issuers and public SHA table.
(defthm ep-public-accepted-original-row-lists
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (credentials (nth 0 parsed)) (proofs (nth 1 parsed))
         (entries (a7-req-plugins request))
         (configs (ep-envelope-credential-configs 0 issuers request))
         (mapped (ep-source-mapped-rows sha credentials))
         (plugins (ep-source-plugin-rows entries proofs))
         (frames (ep-public-verifier-cstmts sha 0 issuers credentials request))
         (context (a7-request-context request)))
    (implies (and (mm-octetsp presentation)
                  (ep-public-presentation-accepts sha shake registry issuers request presentation))
             (and (equal (ep-frame-wire-presentation request parsed) presentation)
                  (<= (len presentation) *a7-max-presentation*)
                  (<= 1 (len credentials)) (<= (len credentials) *a7-max-credentials*)
                  (equal (len credentials) (len configs))
                  (equal (len mapped) (len configs)) (equal (len frames) (len configs))
                  (equal (len plugins) (len proofs)) (<= (len plugins) *a7-max-plugins*)
                  (ep-wire-credentials-fit-p credentials) (ep-wire-plugins-fit-p entries proofs)
                  (equal (ep-parsed-disclosure-counts credentials) (ep-source-disclosure-counts configs))
                  (equal (ep-source-plugin-row-ids plugins) (ep-source-request-plugin-ids entries))
                  (< (len context) (expt 2 32)) (ep-credential-frames-fit-p frames)
                  (equal (nth 0 (ep-public-verifier-statements sha issuers request parsed))
                         (a7-envelope-statement context frames)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-accepted-presentation-wire-framing
                        ep-envelope-credential-parts-of-presentation
                        ep-public-accepted-envelope-value-widths
                        (:instance ep-public-verifier-statement-envelope
                                   (parsed (a7-parse-presentation presentation issuers request))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-public-verifier-cstmts-length
                          ep-source-plugin-rows-aligned ep-source-mapped-rows-length
                          ep-source-disclosure-counts-of-parts ep-envelope-credential-configs-length)))))

(local
 (defthm ep-source-cd5-count-fits
   (let ((proof (octets-to-proof raw)))
     (implies (not (equal proof :invalid))
              (and (natp (nth 7 proof))
                   (<= (nth 7 proof) (len (nth 6 proof)))
                   (equal (len (nth 8 proof)) (nth 7 proof))
                   (equal (len (nth 9 proof)) (nth 7 proof)))))
   :rule-classes nil
   :hints (("Goal" :use (:instance cd5-decode-valid (s raw))
            :in-theory (union-theories (theory 'ground-zero) '(valid-proof-tuple))))))

;; This is the actual row in the full envelope for every registered issuer
;; position. The disclosed words are the successful shared-table OCTETS map.
(defthm ep-public-accepted-original-credential-row
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (credentials (nth 0 parsed)) (credential (nth k credentials))
         (ip (nth k issuers)) (schema (a7-ip-schema ip))
         (indexes (a7-message-indexes request k schema))
         (disclosed (nth 1 indexes)) (committed (nth 0 indexes))
         (width (len (a7-schema-message-types schema)))
         (config (nth k (ep-envelope-credential-configs 0 issuers request)))
         (messages (a7-pc-disclosed credential))
         (scalars (nth k (ep-source-mapped-rows sha credentials)))
         (raw (a7-pc-bbs-proof credential)) (proof (octets-to-proof raw))
         (frames (ep-public-verifier-cstmts sha 0 issuers credentials request))
         (frame (nth k frames)))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp k) (< k (len issuers)))
             (and (equal config (list width (a7-ip-pk ip) (a7-encode-schema schema) disclosed committed))
                  (<= width 128) (equal (len (a7-ip-pk ip)) 96)
                  (mm-valid-indexes-loop disclosed width) (mm-valid-indexes-loop committed width)
                  (mm-disjoint disclosed committed)
                  (equal (len messages) (len disclosed))
                  (<= (len messages) width) (<= (len committed) (- width (len messages)))
                  (equal scalars (ep-envelope-map-octets sha messages))
                  (equal scalars (ep-read-disclosed-scalars sha ip disclosed messages))
                  (true-listp scalars) (mm-valid-scalars scalars) (equal (len scalars) (len messages))
                  (not (equal proof :invalid))
                  (equal (len (nth 6 proof)) (- width (len messages)))
                  (equal (len (nth 8 proof)) (len committed))
                  (equal (len (nth 9 proof)) (len committed))
                  (equal (a7-pc-commitments credential) (nth 8 proof))
                  (equal frame (ep-envelope-config-credential-frame config scalars (nth 8 proof)))
                  (< (len frame) (expt 2 32)))))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-public-accepted-envelope-credential-widths
            ep-public-accepted-envelope-credential-frame ep-public-accepted-envelope-value-widths
            ep-envelope-credential-parts-of-presentation
            (:instance ep-envelope-credential-parts-at (i k)
                       (configs (ep-envelope-credential-configs 0 issuers request))
                       (pcs (nth 0 (a7-parse-presentation presentation issuers request))))
            (:instance ep-source-cd5-count-fits
                       (raw (a7-pc-bbs-proof (nth k (nth 0 (a7-parse-presentation presentation issuers request))))))
            (:instance ep-source-mapped-row-at
                       (credentials (nth 0 (a7-parse-presentation presentation issuers request))))
            (:instance ep-public-verifier-credential-frame-at (i k) (k 0)
                       (pcs (nth 0 (a7-parse-presentation presentation issuers request))))
            (:instance ep-public-credential-scalars-are-octet-map
                       (messages (a7-pc-disclosed (nth k (nth 0 (a7-parse-presentation presentation issuers request))))))
            (:instance ep-provision-scalars-public-shape
                       (messages (a7-pc-disclosed (nth k (nth 0 (a7-parse-presentation presentation issuers request)))))
                       (types (mm-select (a7-schema-message-types (a7-ip-schema (nth k issuers)))
                                (nth 1 (a7-message-indexes request k (a7-ip-schema (nth k issuers)))))))
            (:instance ep-credential-frame-value-width-at
                       (frames (ep-public-verifier-cstmts sha 0 issuers
                                 (nth 0 (a7-parse-presentation presentation issuers request)) request))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-public-verifier-statements
                          ep-envelope-credential-configs-length ep-envelope-credential-parts-length
                          ep-public-verifier-cstmts-length ep-envelope-credential-config-at
                          ep-envelope-credential-config ep-read-disclosed-scalars
                          ep-envelope-map-octets-length mm-failp natp len)))))

(defthm ep-public-accepted-structural-fields-origin
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (entry (nth p (a7-req-plugins request))))
    (implies (consp record)
             (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (ep-public-device-slot-registered-p issuers request p)
                  (equal (ep-accepted-field :presentation record) presentation)
                  (equal (ep-accepted-field :context record) (a7-request-context request))
                  (equal (ep-accepted-field :nonce record) (a7-req-nonce request))
                  (equal (ep-accepted-field :credential-index record) (a7-pe-credential entry))
                  (equal (ep-accepted-field :plugin-index record) p)
                  (equal (ep-accepted-field :credentials record) (nth 0 parsed))
                  (equal (ep-accepted-field :plugin-proofs record) (nth 1 parsed)))))
  :rule-classes nil
  :hints (("Goal" :use ep-public-full-reader-result
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-accepted-fields ep-accepted-field (:definition assoc-equal)
                          consp car-cons cdr-cons (:executable-counterpart equal))))))

;; The selected proof and issuer wire are those of the same original full row.
(defthm ep-public-accepted-selected-wire-origin
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (eph (ep-accepted-field :eph record))
         (k (ep-accepted-field :credential-index record))
         (credential (nth k (ep-accepted-field :credentials record)))
         (raw (a7-pc-bbs-proof credential)))
    (implies (consp record)
             (and (natp k) (< k (len issuers))
                  (equal (ep-accepted-field :issuer-wire bbs) (a7-ip-pk (nth k issuers)))
                  (equal (ep-accepted-field :proof-wire bbs) raw)
                  (equal (ep-accepted-field :proof bbs) (octets-to-proof raw))
                  (equal (ep-accepted-field :presentation-header bbs) (a7-presentation-header request))
                  (equal (ep-accepted-field :wire eph) (nth p (ep-accepted-field :plugin-proofs record))))))
  :rule-classes nil
  :hints (("Goal" :use ep-public-accepted-structural-fields-origin
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-accepted-fields ep-accepted-field (:definition assoc-equal)
                          ep-public-selected-bbs-fields ep-public-selected-eph-fields
                          ep-public-device-slot-registered-p consp car-cons cdr-cons
                          (:executable-counterpart equal))))))

(local
 (defthm ep-accepted-source-device-view
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (statements (ep-public-verifier-statements sha issuers request parsed))
          (device (ep-prepare-public-device-operands sha shake issuers request presentation p)))
     (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                   (ep-public-device-slot-registered-p issuers request p))
              (and (equal (nth 0 device) (nth 0 statements))
                   (equal (nth 1 device) (nth p (nth 1 statements))))))
   :rule-classes nil
   :hints (("Goal" :use (ep-public-full-acceptance-selected-operands
                         ep-public-eph-selected-device-rows
                         (:instance ep-public-eph-checked-device-rows
                                    (device (ep-prepare-public-device-operands sha shake issuers request presentation p))))
            :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-public-device-slot-registered-p nth-0-cons nth-add1 car-cons cdr-cons
                           (:executable-counterpart binary-+) (:executable-counterpart nth)))))))

(local
 (defthm ep-accepted-source-device-export
   (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
          (device (ep-prepare-public-device-operands sha shake issuers request presentation p))
          (eph (ep-accepted-field :eph record)))
     (implies (consp record)
              (and (equal (ep-accepted-field :envelope record) (nth 0 device))
                   (equal (ep-accepted-field :view eph) (nth 1 device)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-public-accepted-fields ep-accepted-field (:definition assoc-equal)
                           ep-public-selected-eph-fields consp car-cons cdr-cons
                           (:executable-counterpart equal)))))))

(defthm ep-public-accepted-envelope-and-view-origin
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (parsed (a7-parse-presentation presentation issuers request))
         (frames (ep-public-verifier-cstmts sha 0 issuers (nth 0 parsed) request))
         (statements (ep-public-verifier-statements sha issuers request parsed)))
    (implies (consp record)
             (and (equal (ep-accepted-field :envelope record)
                         (a7-envelope-statement (a7-request-context request) frames))
                  (equal (ep-accepted-field :view eph) (nth p (nth 1 statements))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-accepted-structural-fields-origin
                        ep-accepted-source-device-export ep-accepted-source-device-view
                        (:instance ep-public-verifier-statement-envelope
                                   (parsed (a7-parse-presentation presentation issuers request))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-presentation-accepts (:executable-counterpart equal))))))

;; Explicitly connect the EPH view in the record to the corresponding
;; committed signed position of the original selected CD-5 proof.
(defthm ep-public-accepted-field-limb-origin
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (eph (ep-accepted-field :eph record))
         (entry (nth p (a7-req-plugins request)))
         (k (a7-pe-credential entry))
         (schema (a7-ip-schema (nth k issuers)))
         (indexes (a7-found-idx (a7-find-attribute schema (a7-pe-attribute entry))))
         (committed (nth 0 (a7-message-indexes request k schema)))
         (pos (cd7-position committed (nth j indexes)))
         (view (ep-accepted-field :view eph)))
    (implies (and (consp record) (natp j) (< j (len indexes)))
             (and (< pos (len committed)) (equal (nth pos committed) (nth j indexes))
                  (equal (nth j (a7-cv-commitments view))
                         (nth pos (nth 8 (ep-accepted-field :proof bbs)))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-accepted-structural-fields-origin
                        ep-public-accepted-selected-wire-origin
                        ep-public-accepted-envelope-and-view-origin
                        ep-public-selected-limb-original-commitment)
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-device-slot-registered-p (:executable-counterpart equal))))))

(local
 (defun ep-source-credential-at-induct (k credentials issuers)
   (if (or (zp k) (endp credentials)) (list credentials issuers)
     (ep-source-credential-at-induct (1- k) (cdr credentials) (cdr issuers)))))

(local
 (defthm ep-source-registered-credential-at
   (let* ((cr (nth k credentials)) (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (digest (ep-read-only-sha256 sha (ep-schema-sha-address schema))))
     (implies (and (ep-public-credentials-ok sha credentials issuers)
                   (natp k) (< k (len credentials)))
              (and (a7-valid-schema schema)
                   (equal (a7-creq-issuer-pk cr) (a7-ip-pk ip))
                   (not (mm-failp digest))
                   (equal (a7-creq-schema-digest cr) digest))))
   :rule-classes nil
   :hints (("Goal" :induct (ep-source-credential-at-induct k credentials issuers)
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-source-credential-at-induct ep-public-credentials-ok natp len nth))))))

;; The wire request and issuer table have the same credential positions.
;; The schema name in the request is the reply at that row's actual address.
(defthm ep-public-accepted-request-credential-origin
  (let* ((credentials (a7-req-credentials request))
         (cr (nth k credentials)) (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (digest (ep-read-only-sha256 sha (ep-schema-sha-address schema))))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp k) (< k (len issuers)))
             (and (equal (len credentials) (len issuers))
                  (a7-valid-schema schema)
                  (equal (a7-creq-issuer-pk cr) (a7-ip-pk ip))
                  (not (mm-failp digest))
                  (equal (a7-creq-schema-digest cr) digest))))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-source-registered-credential-at
                                  (credentials (a7-req-credentials request)))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-public-validate-request)))))

(local
 (defthm ep-source-states-loop-length
   (implies (and (natp x) (natp l))
            (equal (len (a7-states-loop x l c d)) (nfix (- l x))))))

(local
 (defthm ep-source-disclosure-states-length
   (equal (len (a7-disclosure-states request k schema))
          (len (a7-schema-message-types schema)))
   :hints (("Goal" :in-theory (e/d (a7-disclosure-states)
                                    (ev-message-indexes-offset-form))))))

(local
 (defthm ep-source-selected-bbs-disclosure-rows
   (let* ((k (a7-pe-credential (nth p (a7-req-plugins request))))
          (ip (nth k issuers)) (schema (a7-ip-schema ip))
          (indexes (a7-message-indexes request k schema))
          (disclosed (nth 1 indexes)) (committed (nth 0 indexes))
          (parsed (a7-parse-presentation presentation issuers request))
          (pc (nth k (nth 0 parsed)))
          (bbs (ep-public-selected-bbs-fields sha issuers request presentation p)))
     (implies (a7-valid-schema schema)
              (and (equal (ep-accepted-field :disclosure-indexes bbs) disclosed)
                   (equal (ep-accepted-field :committed-indexes bbs) committed)
                   (equal (ep-accepted-field :disclosures bbs)
                          (ep-read-disclosed-scalars sha ip disclosed (a7-pc-disclosed pc)))
                   (equal (ep-accepted-field :outer-commitments bbs) (a7-pc-commitments pc)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-selected-bbs-fields ep-accepted-field (:definition assoc-equal)
                          ep-source-disclosure-states-length ev-3-indexes-are-disclosure-indexes
                          ep-read-disclosed-scalars car-cons cdr-cons (:executable-counterpart equal)
                          nth-0-cons nth-add1 (:executable-counterpart binary-+) (:executable-counterpart nth)))))))

(defthm ep-public-accepted-selected-bbs-disclosure-origin
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (credentials (ep-accepted-field :credentials record))
         (k (ep-accepted-field :credential-index record))
         (config (nth k (ep-envelope-credential-configs 0 issuers request)))
         (bbs (ep-accepted-field :bbs record)))
    (implies (consp record)
             (and (equal (ep-accepted-field :disclosure-indexes bbs) (nth 3 config))
                  (equal (ep-accepted-field :committed-indexes bbs) (nth 4 config))
                  (equal (ep-accepted-field :disclosures bbs) (nth k (ep-source-mapped-rows sha credentials)))
                  (equal (ep-accepted-field :outer-commitments bbs) (nth 8 (ep-accepted-field :proof bbs))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-accepted-structural-fields-origin
                        ep-public-accepted-selected-wire-origin
                        ep-source-selected-bbs-disclosure-rows
                        (:instance ep-public-accepted-request-credential-origin
                                   (k (a7-pe-credential (nth p (a7-req-plugins request)))))
                        (:instance ep-public-accepted-original-credential-row
                                   (k (a7-pe-credential (nth p (a7-req-plugins request))))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-accepted-fields ep-accepted-field (:definition assoc-equal)
                          (:executable-counterpart equal) consp car-cons cdr-cons nth-0-cons nth-add1
                          (:executable-counterpart binary-+) (:executable-counterpart nth))))))

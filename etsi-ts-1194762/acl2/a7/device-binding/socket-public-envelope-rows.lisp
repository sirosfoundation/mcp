; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-verifier-loop")
(local (include-book "../envelope/honest"))
(local (include-book "kestrel/lists-light/subsetp-equal" :dir :system))

;; The registered fields needed to reconstruct each A.7.1.8 credential
;; statement. The order follows the original issuer and request entries.
(defun ep-envelope-credential-config (request k ip)
  (let* ((schema (a7-ip-schema ip))
         (indexes (a7-message-indexes request k schema)))
    (list (len (a7-schema-message-types schema))
          (a7-ip-pk ip)
          (a7-encode-schema schema)
          (nth 1 indexes)
          (nth 0 indexes))))

(defun ep-envelope-credential-configs (k issuers request)
  (declare (xargs :measure (acl2-count issuers)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp issuers)
      nil
    (cons (ep-envelope-credential-config request k (car issuers))
          (ep-envelope-credential-configs (+ 1 k) (cdr issuers) request))))

(defthm ep-envelope-credential-configs-length
  (equal (len (ep-envelope-credential-configs k issuers request))
         (len issuers))
  :hints (("Goal" :induct (ep-envelope-credential-configs k issuers request)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-envelope-credential-configs len)))))

;; This framing uses the registered configuration, the mapped disclosure row,
;; and specifically the original proof's decoded commitment vector.
(defun ep-envelope-config-header (config)
  (a7-tr* *a7-dst-hdr*
          ("protocol" *a7-framework-id*)
          ("api_id" *mm-api-id*)
          ("L" (a7-u16 (nth 0 config)))
          ("schema" (nth 2 config))))

(defun ep-envelope-config-credential-frame (config scalars commitments)
  (a7-tr* *a7-dst-cstmt*
          ("issuer_pk" (nth 1 config))
          ("header" (ep-envelope-config-header config))
          ("L" (a7-u16 (nth 0 config)))
          ("disclosed" (a7-disclosed-octets (nth 3 config) scalars))
          ("committed" (a7-committed-octets (nth 4 config)))
          ("D" (a7-d-octets commitments))))

(defthm ep-envelope-config-header-is-source
  (equal (ep-envelope-config-header (ep-envelope-credential-config request k ip))
         (a7-credential-header ip))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                          '(ep-envelope-config-header ep-envelope-credential-config a7-credential-header)))))

(defthm ep-envelope-config-credential-frame-is-source
  (let ((indexes (a7-message-indexes request k (a7-ip-schema ip))))
    (equal (ep-envelope-config-credential-frame (ep-envelope-credential-config request k ip) scalars commitments)
           (a7-credential-statement ip (nth 1 indexes) scalars (nth 0 indexes) commitments)))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                          '(ep-envelope-config-credential-frame ep-envelope-credential-config
                            ep-envelope-config-header a7-credential-header a7-credential-statement)))))

(local
 (defun ep-envelope-nth-row-induction (i k issuers pcs)
   (declare (xargs :measure (acl2-count issuers)
                   :hints (("Goal" :in-theory (theory 'ground-zero)))))
   (if (or (zp i) (endp issuers)) (list i k issuers pcs)
     (ep-envelope-nth-row-induction (- i 1) (+ 1 k) (cdr issuers) (cdr pcs)))))

(defthm ep-envelope-credential-config-at
  (implies (and (natp k) (natp i) (< i (len issuers)))
           (equal (nth i (ep-envelope-credential-configs k issuers request))
                  (ep-envelope-credential-config request (+ k i) (nth i issuers))))
  :hints (("Goal" :induct (ep-envelope-nth-row-induction i k issuers nil)
           :in-theory (e/d (ep-envelope-credential-configs) (ep-envelope-credential-config)))))

(defthm ep-public-verifier-cstmts-length
  (implies (not (mm-failp (ep-public-verifier-cstmts sha k issuers pcs request)))
           (equal (len (ep-public-verifier-cstmts sha k issuers pcs request))
                  (len (ep-envelope-credential-configs k issuers request))))
  :hints (("Goal" :induct (ep-public-verifier-cstmts sha k issuers pcs request)
           :in-theory (union-theories (theory 'ground-zero)
                        '(len ep-public-verifier-cstmts mm-failp ep-envelope-credential-configs-length)))))

(local
 (defthm ep-public-verifier-cstmt-at
   (let ((cstmts (ep-public-verifier-cstmts sha k issuers pcs request)))
     (implies (and (not (mm-failp cstmts)) (natp k) (natp i) (< i (len issuers)))
              (let* ((ip (nth i issuers))
                     (pc (nth i pcs))
                     (indexes (a7-message-indexes request (+ k i) (a7-ip-schema ip)))
                     (scalars (ep-read-disclosed-scalars sha ip (nth 1 indexes) (a7-pc-disclosed pc))))
                (and (not (mm-failp scalars))
                     (not (mm-failp (nth i cstmts)))
                     (equal (nth i cstmts)
                            (a7-credential-statement ip (nth 1 indexes) scalars (nth 0 indexes)
                                                     (a7-pc-commitments pc)))))))
   :rule-classes nil
   :hints (("Goal" :induct (ep-envelope-nth-row-induction i k issuers pcs)
            :expand ((ep-public-verifier-cstmts sha k issuers pcs request))
            :in-theory (union-theories (theory 'ground-zero)
                        '(natp len nth mm-failp ep-public-verifier-cstmts
                          ep-envelope-nth-row-induction associativity-of-+ commutativity-of-+
                          acl2::commutativity-2-of-+ acl2::fold-consts-in-+ unicity-of-0))))))

(local
 (defthm ep-envelope-config-disclosed-indexes
   (equal (nth 3 (ep-envelope-credential-config request k ip))
          (nth 1 (a7-message-indexes request k (a7-ip-schema ip))))
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                             '(ep-envelope-credential-config))))))

(defthm ep-public-verifier-credential-frame-at
  (let ((cstmts (ep-public-verifier-cstmts sha k issuers pcs request)))
    (implies (and (not (mm-failp cstmts)) (natp k) (natp i) (< i (len issuers)))
             (let* ((ip (nth i issuers))
                    (pc (nth i pcs))
                    (config (nth i (ep-envelope-credential-configs k issuers request)))
                    (scalars (ep-read-disclosed-scalars sha ip (nth 3 config) (a7-pc-disclosed pc))))
               (and (not (mm-failp scalars))
                    (not (mm-failp (nth i cstmts)))
                    (equal (nth i cstmts)
                           (ep-envelope-config-credential-frame config scalars (a7-pc-commitments pc)))))))
  :rule-classes nil
  :hints (("Goal" :use ep-public-verifier-cstmt-at
           :in-theory (union-theories (theory 'ground-zero)
                       '(ep-envelope-credential-config-at ep-envelope-config-disclosed-indexes
                         ep-envelope-config-credential-frame-is-source)))))

(defthm ep-public-verifier-statement-envelope
  (let ((statements (ep-public-verifier-statements sha issuers request parsed))
        (cstmts (ep-public-verifier-cstmts sha 0 issuers (nth 0 parsed) request)))
    (implies (not (mm-failp statements))
             (and (not (mm-failp cstmts))
                  (equal (nth 0 statements) (a7-envelope-statement (a7-request-context request) cstmts)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                          '(ep-public-verifier-statements mm-failp)))))

;; The wire parser copies each disclosed string and raw proof, and its
;; commitment vector comes from the successful BBS proof parse.
(defun ep-envelope-credential-parts-p (configs pcs)
  (if (endp configs)
      (null pcs)
    (let* ((config (car configs))
           (pc (car pcs))
           (proof (octets-to-proof (a7-pc-bbs-proof pc))))
      (and (consp pcs)
           (equal (len (a7-pc-disclosed pc)) (len (nth 3 config)))
           (not (equal proof :invalid))
           (equal (nth 7 proof) (len (nth 4 config)))
           (equal (a7-pc-commitments pc) (nth 8 proof))
           (ep-envelope-credential-parts-p (cdr configs) (cdr pcs))))))

(local
 (defthm ep-parse-disclosed-count
   (implies (and (natp n) (not (equal (a7-parse-disclosed n bytes) :invalid)))
            (equal (len (car (a7-parse-disclosed n bytes))) n))
   :hints (("Goal" :induct (a7-parse-disclosed n bytes)
            :in-theory (union-theories (theory 'ground-zero)
                        '(natp len a7-parse-disclosed))))))

(local
 (defthm ep-parser-credential-parts
   (let ((parsed (a7-parse-credentials k issuers request bytes)))
     (implies (not (equal parsed :invalid))
              (ep-envelope-credential-parts-p (ep-envelope-credential-configs k issuers request) (car parsed))))
   :hints (("Goal" :induct (a7-parse-credentials k issuers request bytes)
            :in-theory (union-theories (theory 'ground-zero)
                        '(a7-parse-credentials ep-envelope-credential-parts-p ep-envelope-credential-configs
                          ep-envelope-credential-config ep-parse-disclosed-count a7-pc-disclosed a7-pc-bbs-proof
                          a7-pc-commitments natp len))))))

(defthm ep-envelope-credential-parts-of-presentation
  (let ((parsed (a7-parse-presentation presentation issuers request)))
    (implies (not (equal parsed :invalid))
             (ep-envelope-credential-parts-p (ep-envelope-credential-configs 0 issuers request) (nth 0 parsed))))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                          '(a7-parse-presentation ep-parser-credential-parts)))))

(defthm ep-envelope-credential-parts-length
  (implies (ep-envelope-credential-parts-p configs pcs)
           (equal (len pcs) (len configs)))
  :hints (("Goal" :induct (ep-envelope-credential-parts-p configs pcs)
           :in-theory (union-theories (theory 'ground-zero)
                       '(ep-envelope-credential-parts-p len)))))

(defthm ep-envelope-credential-parts-at
  (implies (and (ep-envelope-credential-parts-p configs pcs) (natp i) (< i (len configs)))
           (let* ((config (nth i configs))
                  (pc (nth i pcs))
                  (proof (octets-to-proof (a7-pc-bbs-proof pc))))
             (and (equal (len (a7-pc-disclosed pc)) (len (nth 3 config)))
                  (not (equal proof :invalid))
                  (equal (nth 7 proof) (len (nth 4 config)))
                  (equal (a7-pc-commitments pc) (nth 8 proof)))))
  :rule-classes nil
  :hints (("Goal" :induct (ep-envelope-nth-row-induction i 0 configs pcs)
           :in-theory (union-theories (theory 'ground-zero)
                       '(ep-envelope-credential-parts-p ep-envelope-nth-row-induction natp len nth)))))

(local
 (defthm ep-envelope-valid-issuer-key-width
   (implies (not (equal (mm-octets-to-pubkey pk) :invalid))
            (equal (len pk) 96))
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero) '(mm-octets-to-pubkey))))))

;; The wire parser determines N. The full BBS check also enforces that the
;; number U of hidden responses is L minus the registered disclosure count.
(defthm ep-envelope-credential-widths-of-public-bbs-guards
  (let* ((schema (a7-ip-schema ip))
         (config (ep-envelope-credential-config request k ip))
         (width (nth 0 config))
         (disclosed (nth 3 config))
         (committed (nth 4 config))
         (proof (octets-to-proof (a7-pc-bbs-proof pc))))
    (implies
     (and (a7-valid-schema schema)
          (ep-provisioned-cd7-guards sha (a7-ip-pk ip) (a7-pc-bbs-proof pc) (a7-credential-header ip)
                                    (a7-presentation-header request) (a7-pc-disclosed pc)
                                    (a7-pc-commitments pc) (a7-schema-message-types schema)
                                    (a7-disclosure-states request k schema)))
     (and (<= width 128)
          (equal (len (nth 1 config)) 96)
          (mm-valid-indexes-loop disclosed width)
          (mm-valid-indexes-loop committed width)
          (mm-disjoint disclosed committed)
          (equal (len (nth 6 proof)) (- width (len disclosed)))
          (equal (nth 7 proof) (len committed))
          (equal (a7-pc-commitments pc) (nth 8 proof)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-3-indexes-are-disclosure-indexes (schema (a7-ip-schema ip)))
                        (:instance ev-len-message-types-of-valid (schema (a7-ip-schema ip)))
                        (:instance mm-disclosure-indexes-valid
                                   (message-disclosures (a7-disclosure-states request k (a7-ip-schema ip)))
                                   (l (len (a7-schema-message-types (a7-ip-schema ip))))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-envelope-credential-config ep-provisioned-cd7-guards
                          ep-envelope-valid-issuer-key-width mm-valid-indexes)))))

(local
 (defun ep-credentials-at-induction (k credentials issuers)
   (declare (xargs :measure (acl2-count credentials)
                   :hints (("Goal" :in-theory (theory 'ground-zero)))))
   (if (or (zp k) (endp credentials)) (list k credentials issuers)
     (ep-credentials-at-induction (- k 1) (cdr credentials) (cdr issuers)))))

(local
 (defthm ep-public-credentials-check-at
   (implies (and (ep-public-credentials-ok sha credentials issuers)
                 (natp k) (< k (len credentials)))
            (let* ((credential (nth k credentials))
                   (schema (a7-ip-schema (nth k issuers))))
              (and (a7-valid-schema schema)
                   (a7-disclose-ok (a7-creq-disclose credential) schema -1))))
   :hints (("Goal" :induct (ep-credentials-at-induction k credentials issuers)
            :expand ((ep-public-credentials-ok sha credentials issuers))
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-credentials-at-induction natp len nth ep-public-credentials-ok))))))

(local
 (defthm ep-public-request-credential-properties
   (implies (and (equal (ep-public-validate-request sha request issuers) :valid)
                 (natp k) (< k (len issuers)))
            (let ((schema (a7-ip-schema (nth k issuers))))
              (and (a7-valid-schema schema)
                   (a7-disclose-ok (a7-creq-disclose (nth k (a7-req-credentials request))) schema -1))))
   :hints (("Goal" :use (:instance ep-public-credentials-check-at
                                  (credentials (a7-req-credentials request)))
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-validate-request))))))

;; Every accepted row supplies the structural conditions needed by the
;; native all-row envelope builder, including rows without the device plugin.
(defthm ep-public-accepted-envelope-credential-widths
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (pc (nth k (nth 0 parsed)))
         (config (nth k (ep-envelope-credential-configs 0 issuers request)))
         (width (nth 0 config))
         (disclosed (nth 3 config))
         (committed (nth 4 config))
         (proof (octets-to-proof (a7-pc-bbs-proof pc))))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp k) (< k (len issuers)))
             (and (<= width 128)
                  (equal (len (nth 1 config)) 96)
                  (mm-valid-indexes-loop disclosed width)
                  (mm-valid-indexes-loop committed width)
                  (mm-disjoint disclosed committed)
                  (equal (len (nth 6 proof)) (- width (len disclosed)))
                  (equal (nth 7 proof) (len committed))
                  (equal (a7-pc-commitments pc) (nth 8 proof)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-public-all-bbs-at
                                   (parsed (a7-parse-presentation presentation issuers request))
                                   (ph (a7-presentation-header request)) (n (len issuers)))
                        (:instance ep-envelope-credential-widths-of-public-bbs-guards
                                   (ip (nth k issuers))
                                   (pc (nth k (nth 0 (a7-parse-presentation presentation issuers request))))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-public-bbs-at
                          ep-public-request-credential-properties ep-envelope-credential-config-at natp len)))))

;; The scalar vector is an ordered map of the exact raw disclosed OCTETS.
;; Since SHA is a function here, identical inputs in any credential row
;; produce the same scalar, including when a lookup is reused by BBS.
(defun ep-envelope-map-octets (sha messages)
  (if (endp messages) nil
    (cons (ep-read-only-xmd-word sha (car messages) (mm-map-dst *mm-api-id*) *mm-r*)
          (ep-envelope-map-octets sha (cdr messages)))))

(defthm ep-envelope-map-octets-length
  (equal (len (ep-envelope-map-octets sha messages)) (len messages))
  :hints (("Goal" :induct (ep-envelope-map-octets sha messages)
           :in-theory (union-theories (theory 'ground-zero)
                       '(ep-envelope-map-octets len)))))

(local
 (defthm ep-envelope-map-of-typed-row
   (implies (and (ev-all-octets-p types)
                 (equal (len types) (len messages))
                 (not (mm-failp (ep-read-messages-loop sha messages types))))
            (equal (ep-read-messages-loop sha messages types) (ep-envelope-map-octets sha messages)))
   :hints (("Goal" :induct (ep-read-messages-loop sha messages types)
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-read-messages-loop ep-envelope-map-octets ev-all-octets-p len mm-failp))))))

(local
 (defthm ep-envelope-provision-map-of-typed-row
   (implies (and (ev-all-octets-p types)
                 (not (mm-failp (ep-provision-scalars sha messages types))))
            (equal (ep-provision-scalars sha messages types) (ep-envelope-map-octets sha messages)))
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                             '(ep-provision-scalars ep-envelope-map-of-typed-row mm-failp))))))

(defthm ep-public-credential-scalars-are-octet-map
  (let* ((ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (d-idx (nth 1 (a7-message-indexes request k schema)))
         (scalars (ep-read-disclosed-scalars sha ip d-idx messages)))
    (implies (and (equal (ep-public-validate-request sha request issuers) :valid)
                  (natp k) (< k (len issuers)) (not (mm-failp scalars)))
             (equal scalars (ep-envelope-map-octets sha messages))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-all-octets-of-select-for-disclose-ok
                                   (schema (a7-ip-schema (nth k issuers)))
                                   (sub (nth 1 (a7-message-indexes request k (a7-ip-schema (nth k issuers)))))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-read-disclosed-scalars ep-envelope-provision-map-of-typed-row
                          ep-public-request-credential-properties acl2::subsetp-equal-self)))))

;; The row exports the same XMD scalars and original commitments that occur
;; in the single envelope of the accepted public-world execution.
(defthm ep-public-accepted-envelope-credential-frame
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (pcs (nth 0 parsed))
         (pc (nth k pcs))
         (configs (ep-envelope-credential-configs 0 issuers request))
         (config (nth k configs))
         (messages (a7-pc-disclosed pc))
         (mapped (ep-envelope-map-octets sha messages))
         (frames (ep-public-verifier-cstmts sha 0 issuers pcs request))
         (statements (ep-public-verifier-statements sha issuers request parsed)))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp k) (< k (len issuers)))
             (and (equal (len pcs) (len configs))
                  (equal (len frames) (len configs))
                  (equal (len mapped) (len (nth 3 config)))
                  (equal (nth k frames)
                         (ep-envelope-config-credential-frame config mapped (a7-pc-commitments pc)))
                  (equal (nth 0 statements) (a7-envelope-statement (a7-request-context request) frames)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-public-verifier-statement-envelope
                                   (parsed (a7-parse-presentation presentation issuers request)))
                        (:instance ep-public-verifier-credential-frame-at (i k) (k 0)
                                   (pcs (nth 0 (a7-parse-presentation presentation issuers request))))
                        (:instance ep-envelope-credential-parts-of-presentation)
                        (:instance ep-envelope-credential-parts-length
                                   (configs (ep-envelope-credential-configs 0 issuers request))
                                   (pcs (nth 0 (a7-parse-presentation presentation issuers request))))
                        (:instance ep-envelope-credential-parts-at (i k)
                                   (configs (ep-envelope-credential-configs 0 issuers request))
                                   (pcs (nth 0 (a7-parse-presentation presentation issuers request))))
                        (:instance ep-public-credential-scalars-are-octet-map
                                   (messages (a7-pc-disclosed
                                              (nth k (nth 0 (a7-parse-presentation presentation issuers request)))))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-public-verifier-cstmts-length
                          ep-envelope-credential-configs-length ep-envelope-map-octets-length
                          ep-envelope-credential-config-at ep-envelope-config-disclosed-indexes natp len)))))

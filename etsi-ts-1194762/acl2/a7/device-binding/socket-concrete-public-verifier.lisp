; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-public-full-reader")

;; Compare the public table with the actual CD7 setup and proof challenge
;; hash calls at one original credential position.
(defun ep-concrete-cd7-sha-agrees (sha ip pc request ph k)
  (let* ((schema (a7-ip-schema ip)) (pk (a7-ip-pk ip))
         (header (a7-credential-header ip)) (proof (a7-pc-bbs-proof pc))
         (values (a7-pc-disclosed pc)) (commitments (a7-pc-commitments pc))
         (types (a7-schema-message-types schema))
         (states (a7-disclosure-states request k schema))
         (address (ep-cd7-proof-challenge-preimage pk proof header ph values commitments types states)))
    (and (ep-cd7-setup-agrees sha pk header values types states)
         (ep-three-sha-agree sha address (cd7-proof-dst *mm-api-id*)))))

(local
 (defthm ep-concrete-cd7-numeric-challenge
   (implies (ep-three-sha-agree sha address (cd7-proof-dst *mm-api-id*))
            (equal (ep-read-only-xmd-word sha address (cd7-proof-dst *mm-api-id*) *mm-r*)
                   (mm-hash-to-scalar address (cd7-proof-dst *mm-api-id*))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-read-only-xmd-word-agrees (msg address)
                             (dst (cd7-proof-dst *mm-api-id*)) (modulus *mm-r*))
                  (:instance ep-xmd-48-via-sha256-inputs (msg address) (dst (cd7-proof-dst *mm-api-id*))))
            :in-theory (e/d (ep-three-sha-agree mm-hash-to-scalar ep-reduce-word mm-failp)
                            (mm-expand-message-xmd ep-xmd-48-sha256-inputs a7-sha256
                             ep-read-only-sha-agrees mm-os2ip mod take))))))

(local
 (defthm ep-concrete-cd7-acceptance-checks
   (let* ((pr (octets-to-proof proof))
          (address (ep-cd7-proof-challenge-preimage pk proof header ph values commitments types states)))
     (iff (equal (cd7-proof-verify pk proof header ph values commitments types states) :valid)
          (and (cd7-verify-checks pk proof header ph values commitments types states)
               (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-octets-to-pubkey pk))
               (equal (mm-hash-to-scalar address (cd7-proof-dst *mm-api-id*)) (nth 10 pr)))))
   :rule-classes nil
   :hints (("Goal" :use (:instance cd7-proof-verify-accepts
                                  (disclosed-messages values) (message-types types) (message-disclosures states))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-cd7-proof-challenge-preimage))))))

(defthm ep-public-bbs-at-iff-concrete
  (let* ((ip (nth k issuers)) (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip)))
    (implies (ep-concrete-cd7-sha-agrees sha ip pc request ph k)
             (iff (ep-public-bbs-at sha issuers request parsed ph k)
                  (and (not (mm-failp (a7-credential-header ip)))
                       (equal (cd7-proof-verify (a7-ip-pk ip) (a7-pc-bbs-proof pc) (a7-credential-header ip)
                                                ph (a7-pc-disclosed pc) (a7-pc-commitments pc)
                                                (a7-schema-message-types schema)
                                                (a7-disclosure-states request k schema)) :valid)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-concrete-cd7-acceptance-checks
                            (pk (a7-ip-pk (nth k issuers))) (header (a7-credential-header (nth k issuers)))
                            (proof (a7-pc-bbs-proof (nth k (nth 0 parsed))))
                            (values (a7-pc-disclosed (nth k (nth 0 parsed))))
                            (commitments (a7-pc-commitments (nth k (nth 0 parsed))))
                            (types (a7-schema-message-types (a7-ip-schema (nth k issuers))))
                            (states (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))
                 (:instance ep-concrete-cd7-numeric-challenge
                            (address (ep-cd7-proof-challenge-preimage
                             (a7-ip-pk (nth k issuers)) (a7-pc-bbs-proof (nth k (nth 0 parsed)))
                             (a7-credential-header (nth k issuers)) ph (a7-pc-disclosed (nth k (nth 0 parsed)))
                             (a7-pc-commitments (nth k (nth 0 parsed)))
                             (a7-schema-message-types (a7-ip-schema (nth k issuers)))
                             (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-bbs-at ep-concrete-cd7-sha-agrees
                          ep-provisioned-cd7-guards-at-source ep-provisioned-cd7-preimage-at-source)))))

;; Compare actual primitive replies. A failing source hash is an outcome of
;; the primitive, not a condition requiring a successful device proof.
(defun ep-concrete-device-hashes-agree (sha shake ec view params proof bits)
  (acl2::b* ((decoded (ep-decode-params params))
             ((when (or (eq decoded :invalid) (not (equal (nth 0 decoded) 1)))) t)
             (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded)))
             ((when (eq pr :invalid)) t)
             (msg (ep-device-message-from-proof ec view params pr))
             (inner (a7-sha256 msg))
             (address (ep-binding-input-from-logical-address (ep-logical-device-address msg pr)))
             (root (a7-sha256 address)))
    (and (equal (ep-read-only-sha256 sha msg) inner)
         (or (mm-failp inner)
             (and (equal (ep-read-only-sha256 sha address) root)
                  (or (mm-failp root)
                      (ep-read-only-ecdsa-pop-challenges-agree sha shake root
                         (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded)) (nth 1 decoded))))))))

(local
 (defthm ep-concrete-device-equations-match
   (equal (ep-device-equations-at-inputs (ep-device-proof-inputs ec view params proof bits) view bits)
          (ep-device-proof-body ec view params proof bits))
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-device-equations-at-inputs ep-device-proof-body))))))

(local
 (defthm ep-concrete-device-binding-hash
   (equal (ep-proof-binding-digest msg pr)
          (a7-sha256 (ep-binding-input-from-logical-address (ep-logical-device-address msg pr))))
   :hints (("Goal" :use (ep-logical-address-encodes-binding-input
                         (:instance ep-binding-digest-as-sha256
                                    (k (ep-pr-k-oct pr)) (tr (ep-pr-tr-ann pr)) (oc (ep-pr-oc-first-oct pr))
                                    (link (ep-pr-link-oct pr)) (sm (ep-pr-sm-first-oct pr))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-proof-binding-digest))))))

(local
 (defthm ep-concrete-device-observation-value
   (let* ((msg (nth 0 key)) (inner (a7-sha256 msg))
          (input (ep-binding-input-from-logical-address key)) (root (a7-sha256 input)))
     (implies (and (equal (ep-read-only-sha256 sha msg) inner)
                   (or (mm-failp inner)
                       (and (equal (ep-read-only-sha256 sha input) root)
                            (or (mm-failp root)
                                (ep-read-only-raw-agrees sha shake (ep-derivation-address :sm-bits root 0))))))
              (equal (ep-read-only-device-observation sha shake key)
                     (cond ((mm-failp inner) inner)
                           ((mm-failp root) root)
                           (t (list inner (mod (mm-os2ip inner) *ep-p256-n*)
                                    root (ep-sm-challenge-octets root)))))))
   :rule-classes nil
   :hints (("Goal" :use (ep-read-only-device-observation-agrees
                         (:instance ep-device-message-digest-reuse (msg (nth 0 key))
                                    (k (nth 1 key)) (tr (nth 2 key)) (oc (nth 3 key))
                                    (link (nth 4 key)) (sm (nth 5 key))))
            :in-theory (e/d (ep-read-only-device-agrees ep-read-only-device-observation
                             ep-read-only-sha-agrees ep-binding-input-from-logical-address)
                            (ep-root-input-with-digest ep-binding-hash-input ep-derivation-address
                             ep-read-only-raw-agrees ep-read-only-raw-digest mm-failp mod mm-os2ip
                             a7-sha256 ep-read-only-sha256 ep-sm-challenge-octets))))))

(defmacro ep-concrete-device-terms (body)
  `(let* ((decoded (ep-decode-params params))
          (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded)))
          (msg (ep-device-message-from-proof ec view params pr))
          (key (ep-logical-device-address msg pr)))
     (declare (ignorable decoded pr msg key))
     ,body))

(local
 (defthm ep-concrete-device-preparation-agrees
   (let ((source (ep-device-proof-inputs ec view params proof bits))
         (public (ep-read-only-prepare-device sha shake ec view params proof bits)))
     (implies (ep-concrete-device-hashes-agree sha shake ec view params proof bits)
              (and (iff (mm-failp public) (mm-failp source))
                   (implies (not (mm-failp source)) (equal public source)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-concrete-device-observation-value
                             (key (ep-concrete-device-terms key)))
                  (:instance ep-read-only-ecdsa-pop-challenges-correct
                             (root (ep-concrete-device-terms (ep-proof-binding-digest msg pr)))
                             (count (* 2 (ep-limbs-per-coordinate bits) (nth 2 (ep-decode-params params))))
                             (profile (nth 1 (ep-decode-params params))) (b-c (nth 3 (ep-decode-params params)))))
            :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-concrete-device-hashes-agree ep-concrete-device-binding-hash
                           ep-device-proof-inputs ep-read-only-prepare-device ep-read-only-device-inputs
                           ep-device-message-representative ep-logical-device-address
                           ep-read-only-ecdsa-pop-challenges-agree mm-failp nth-0-cons nth-add1 car-cons cdr-cons
                           (:executable-counterpart binary-+) (:executable-counterpart nth)
                           (:executable-counterpart equal) (:type-prescription mod)))))))

(defthm ep-public-device-body-iff-concrete
  (implies (ep-concrete-device-hashes-agree sha shake ec view params proof bits)
           (iff (eq (ep-read-only-device-proof-body sha shake ec view params proof bits) :valid)
                (eq (ep-device-proof-body ec view params proof bits) :valid)))
  :rule-classes nil
  :hints (("Goal" :use (ep-concrete-device-preparation-agrees ep-concrete-device-equations-match)
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-read-only-device-proof-body
                          ep-device-equations-at-inputs mm-failp (:executable-counterpart equal))))))

(local
 (defun ep-source-bbs-entry-ok (ip pc request ph k)
   (let ((schema (a7-ip-schema ip)) (header (a7-credential-header ip)))
     (and (not (mm-failp header))
          (equal (cd7-proof-verify (a7-ip-pk ip) (a7-pc-bbs-proof pc) header ph
                                  (a7-pc-disclosed pc) (a7-pc-commitments pc)
                                  (a7-schema-message-types schema)
                                  (a7-disclosure-states request k schema)) :valid)))))

(local
 (defun ep-source-bbs-prefix (k issuers pcs request ph n)
   (if (zp n) t
     (and (ep-source-bbs-prefix k issuers pcs request ph (1- n))
          (ep-source-bbs-entry-ok (nth (1- n) issuers) (nth (1- n) pcs) request ph (+ k (1- n)))))))

(local
 (defthm ep-source-bbs-prefix-cons
   (implies (and (natp k) (natp n))
            (equal (ep-source-bbs-prefix k issuers pcs request ph (1+ n))
                   (and (ep-source-bbs-entry-ok (car issuers) (car pcs) request ph k)
                        (ep-source-bbs-prefix (1+ k) (cdr issuers) (cdr pcs) request ph n))))
   :hints (("Goal" :induct (ep-source-bbs-prefix k issuers pcs request ph n)
            :in-theory (e/d (ep-source-bbs-prefix nth)
                            (ep-source-bbs-entry-ok))))))

(local
 (defthm ep-source-bbs-prefix-empty
   (ep-source-bbs-prefix k issuers pcs request ph 0)))

(local
 (defthm ep-source-bbs-prefix-iff-full-loop
   (implies (natp k)
            (iff (ep-source-bbs-prefix k issuers pcs request ph (len issuers))
                 (not (mm-failp (a7-verify-bbs-proofs k issuers pcs request ph)))))
   :rule-classes nil
   :hints (("Goal" :induct (a7-verify-bbs-proofs k issuers pcs request ph)
            :in-theory (union-theories (theory 'ground-zero)
                        '(a7-verify-bbs-proofs ep-source-bbs-prefix-cons ep-source-bbs-entry-ok
                          ep-source-bbs-prefix-empty mm-failp len natp))))))

(defun ep-concrete-bbs-prefix-sha-agrees (sha issuers request parsed ph n)
  (if (zp n) t
    (and (ep-concrete-bbs-prefix-sha-agrees sha issuers request parsed ph (1- n))
         (ep-concrete-cd7-sha-agrees sha (nth (1- n) issuers) (nth (1- n) (nth 0 parsed)) request ph (1- n)))))

(local
 (defthm ep-public-bbs-prefix-iff-source-prefix
   (implies (ep-concrete-bbs-prefix-sha-agrees sha issuers request parsed ph n)
            (iff (ep-public-all-bbs sha issuers request parsed ph n)
                 (ep-source-bbs-prefix 0 issuers (nth 0 parsed) request ph n)))
   :rule-classes nil
   :hints (("Goal" :induct (ep-concrete-bbs-prefix-sha-agrees sha issuers request parsed ph n)
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-concrete-bbs-prefix-sha-agrees ep-public-all-bbs ep-source-bbs-prefix
                          ep-source-bbs-entry-ok acl2::unicity-of-0)))
           (and stable-under-simplificationp
                '(:use (:instance ep-public-bbs-at-iff-concrete (k (1- n))))))))

(defthm ep-public-all-bbs-iff-concrete
  (implies (ep-concrete-bbs-prefix-sha-agrees sha issuers request parsed ph (len issuers))
           (iff (ep-public-all-bbs sha issuers request parsed ph (len issuers))
                (not (mm-failp (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request ph)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-source-bbs-prefix-iff-full-loop (k 0) (pcs (nth 0 parsed)))
                        (:instance ep-public-bbs-prefix-iff-source-prefix (n (len issuers))))
           :in-theory (union-theories (theory 'minimal-theory) '((:executable-counterpart natp))))))

(defmacro ep-concrete-plugin-terms (body)
  `(let* ((entry (nth p (a7-req-plugins request)))
          (pid (a7-pe-plugin-id entry)) (params (a7-pe-params entry))
          (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
          (view (nth p (nth 1 statements))) (proof (nth p (nth 1 parsed)))
          (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
     (declare (ignorable pid params ec view proof bits))
     ,body))

(defun ep-concrete-plugin-hashes-agree (sha shake request parsed statements p)
  (ep-concrete-plugin-terms
   (implies (and (equal pid *a7-plugin-id-device-binding*)
                 (not (eq bits :invalid))
                 (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits))))
            (ep-concrete-device-hashes-agree sha shake ec view params proof bits))))

(defthm ep-public-plugin-at-iff-concrete
  (ep-concrete-plugin-terms
   (implies (ep-concrete-plugin-hashes-agree sha shake request parsed statements p)
            (iff (ep-public-plugin-at sha shake request parsed statements p)
                 (not (mm-failp (ep-envelope-verify pid ec view params proof))))))
  :rule-classes nil
  :hints (("Goal" :use
           ((:instance ep-public-device-body-iff-concrete
                       (ec (ep-concrete-plugin-terms ec)) (view (ep-concrete-plugin-terms view))
                       (params (ep-concrete-plugin-terms params)) (proof (ep-concrete-plugin-terms proof))
                       (bits (ep-concrete-plugin-terms bits))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-concrete-plugin-hashes-agree ep-public-plugin-at
                          ep-envelope-verify ep-device-verify mm-failp (:executable-counterpart equal))))))

(local
 (defun ep-source-plugin-entry-ok (p entry view proof nonce env)
   (not (mm-failp (ep-envelope-verify (a7-pe-plugin-id entry) (a7-env-context nonce env p)
                                    view (a7-pe-params entry) proof)))))

(local
 (defun ep-source-plugin-prefix (p entries views proofs nonce env n)
   (if (zp n) t
     (and (ep-source-plugin-prefix p entries views proofs nonce env (1- n))
          (ep-source-plugin-entry-ok (+ p (1- n)) (nth (1- n) entries) (nth (1- n) views)
                                     (nth (1- n) proofs) nonce env)))))

(local
 (defthm ep-source-plugin-prefix-cons
   (implies (and (natp p) (natp n))
            (equal (ep-source-plugin-prefix p entries views proofs nonce env (1+ n))
                   (and (ep-source-plugin-entry-ok p (car entries) (car views) (car proofs) nonce env)
                        (ep-source-plugin-prefix (1+ p) (cdr entries) (cdr views) (cdr proofs) nonce env n))))
   :hints (("Goal" :induct (ep-source-plugin-prefix p entries views proofs nonce env n)
            :in-theory (e/d (ep-source-plugin-prefix nth)
                            (ep-source-plugin-entry-ok))))))

(local
 (defthm ep-source-plugin-prefix-empty
   (ep-source-plugin-prefix p entries views proofs nonce env 0)))

(local
 (defthm ep-source-plugin-prefix-iff-full-loop
   (implies (natp p)
            (iff (ep-source-plugin-prefix p entries views proofs nonce env (len entries))
                 (not (mm-failp (ep-envelope-verify-entries p entries views proofs nonce env)))))
   :rule-classes nil
   :hints (("Goal" :induct (ep-envelope-verify-entries p entries views proofs nonce env)
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-envelope-verify-entries ep-source-plugin-prefix-cons ep-source-plugin-prefix-empty
                          ep-source-plugin-entry-ok mm-failp len natp))))))

(defun ep-concrete-plugin-prefix-hashes-agree (sha shake request parsed statements n)
  (if (zp n) t
    (and (ep-concrete-plugin-prefix-hashes-agree sha shake request parsed statements (1- n))
         (ep-concrete-plugin-hashes-agree sha shake request parsed statements (1- n)))))

(local
 (defthm ep-public-plugin-prefix-iff-source-prefix
   (implies (ep-concrete-plugin-prefix-hashes-agree sha shake request parsed statements n)
            (iff (ep-public-all-plugins sha shake request parsed statements n)
                 (ep-source-plugin-prefix 0 (a7-req-plugins request) (nth 1 statements) (nth 1 parsed)
                                          (a7-req-nonce request) (nth 0 statements) n)))
   :rule-classes nil
   :hints (("Goal" :induct (ep-concrete-plugin-prefix-hashes-agree sha shake request parsed statements n)
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-concrete-plugin-prefix-hashes-agree ep-public-all-plugins ep-source-plugin-prefix
                          ep-source-plugin-entry-ok acl2::unicity-of-0)))
           (and stable-under-simplificationp
                '(:use (:instance ep-public-plugin-at-iff-concrete (p (1- n))))))))

(defthm ep-public-all-plugins-iff-concrete
  (let ((entries (a7-req-plugins request)))
    (implies (ep-concrete-plugin-prefix-hashes-agree sha shake request parsed statements (len entries))
             (iff (ep-public-all-plugins sha shake request parsed statements (len entries))
                  (not (mm-failp (ep-envelope-verify-entries 0 entries (nth 1 statements) (nth 1 parsed)
                                                             (a7-req-nonce request) (nth 0 statements)))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-source-plugin-prefix-iff-full-loop (p 0) (entries (a7-req-plugins request))
                                   (views (nth 1 statements)) (proofs (nth 1 parsed)) (nonce (a7-req-nonce request))
                                   (env (nth 0 statements)))
                        (:instance ep-public-plugin-prefix-iff-source-prefix (n (len (a7-req-plugins request)))))
           :in-theory (union-theories (theory 'minimal-theory) '((:executable-counterpart natp))))))

;; Invalid schemas veto both request validators before their digest matters.
(defun ep-concrete-schema-sha-agrees (sha credentials issuers)
  (if (endp credentials) t
    (let ((schema (a7-ip-schema (car issuers))))
      (and (implies (a7-valid-schema schema)
                    (ep-read-only-sha-agrees sha (ep-schema-sha-address schema)))
           (ep-concrete-schema-sha-agrees sha (cdr credentials) (cdr issuers))))))

(local
 (defthm ep-concrete-schema-credentials-at-source
   (implies (ep-concrete-schema-sha-agrees sha credentials issuers)
            (equal (ep-public-credentials-ok sha credentials issuers)
                   (a7-credentials-ok credentials issuers)))
   :hints (("Goal" :induct (ep-concrete-schema-sha-agrees sha credentials issuers)
            :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-concrete-schema-sha-agrees ep-public-credentials-ok a7-credentials-ok
                           ep-schema-sha-address ep-read-only-sha-agrees a7-schema-digest))))))

(local
 (defthm ep-concrete-schema-request-at-source
   (implies (ep-concrete-schema-sha-agrees sha (a7-req-credentials request) issuers)
            (equal (ep-public-validate-request sha request issuers)
                   (a7-validate-request request issuers)))
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                '(ep-public-validate-request a7-validate-request ep-concrete-schema-credentials-at-source))))))

;; Compare the named primitive calls on the original raw presentation. The
;; earlier guards select the phases reached by the original full verifier.
(defun ep-concrete-full-verifier-reads-agree (sha shake registry issuers request presentation)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (ph (a7-presentation-header request))
         (statements (a7-verifier-statements issuers request parsed))
         (entries (a7-req-plugins request)))
    (and (ep-concrete-schema-sha-agrees sha (a7-req-credentials request) issuers)
         (implies (and (equal (a7-validate-request request issuers) :valid)
                       (not (mm-failp (ep-envelope-check-entries registry issuers entries)))
                       (not (eq parsed :invalid)) (not (mm-failp ph)))
                  (and (ep-concrete-bbs-prefix-sha-agrees sha issuers request parsed ph (len issuers))
                       (implies (not (mm-failp (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request ph)))
                                (and (ep-credential-map-rows-agree sha 0 issuers (nth 0 parsed) request)
                                     (implies (not (mm-failp statements))
                                              (ep-concrete-plugin-prefix-hashes-agree sha shake request parsed
                                                                                   statements (len entries))))))))))

;; Full verdict equivalence includes every credential and plugin. It does
;; not assert identical error codes or short-circuit evaluation order.
(defthm ep-public-presentation-accepts-iff-concrete
  (implies (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation)
           (iff (ep-public-presentation-accepts sha shake registry issuers request presentation)
                (not (mm-failp (ep-verify-presentation registry issuers request presentation)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-public-all-bbs-iff-concrete
                                  (parsed (a7-parse-presentation presentation issuers request))
                                  (ph (a7-presentation-header request)))
                        (:instance ep-public-all-plugins-iff-concrete
                                  (parsed (a7-parse-presentation presentation issuers request))
                                  (statements (a7-verifier-statements issuers request
                                                 (a7-parse-presentation presentation issuers request)))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-concrete-full-verifier-reads-agree ep-public-presentation-accepts ep-verify-presentation
                          ep-concrete-schema-request-at-source ep-public-verifier-statements-at-source
                          mm-failp (:executable-counterpart equal))))))

;; The generic A.7.1 registry leaves the device dispatch uninterpreted.
;; Compare only its named device callbacks at the original call sites.
(defun ep-concrete-a7-device-request-agrees (registry issuers entries)
  (declare (xargs :measure (acl2-count entries)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp entries) t
    (let* ((entry (car entries)) (pid (a7-pe-plugin-id entry))
           (schema (a7-ip-schema (nth (a7-pe-credential entry) issuers)))
           (attr (a7-found-attr (a7-find-attribute schema (a7-pe-attribute entry))))
           (params (a7-pe-params entry)))
      (and (implies (and (member-equal pid registry) (equal pid *a7-plugin-id-device-binding*))
                    (equal (a7-plugin-check-request pid attr params)
                           (ep-envelope-check-request pid attr params)))
           (ep-concrete-a7-device-request-agrees registry issuers (cdr entries))))))

(defun ep-concrete-a7-device-verify-agrees (p entries views proofs nonce env)
  (declare (xargs :measure (acl2-count entries)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp entries) t
    (let* ((entry (car entries)) (pid (a7-pe-plugin-id entry))
           (ec (a7-env-context nonce env p)) (params (a7-pe-params entry)))
      (and (implies (equal pid *a7-plugin-id-device-binding*)
                    (equal (a7-plugin-verify pid ec (car views) params (car proofs))
                           (ep-device-verify ec (car views) params (car proofs))))
           (ep-concrete-a7-device-verify-agrees (1+ p) (cdr entries) (cdr views) (cdr proofs) nonce env)))))

(local
 (defthm ep-concrete-a7-request-dispatch
   (implies (ep-concrete-a7-device-request-agrees registry issuers entries)
            (equal (a7-check-entries registry issuers entries)
                   (ep-envelope-check-entries registry issuers entries)))
   :hints (("Goal" :induct (ep-concrete-a7-device-request-agrees registry issuers entries)
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-concrete-a7-device-request-agrees ep-envelope-check-entries
                           a7-check-entries ep-envelope-check-request mm-failp))))))

(local
 (defthm ep-concrete-a7-plugin-dispatch
   (implies (ep-concrete-a7-device-verify-agrees p entries views proofs nonce env)
            (equal (a7-verify-plugin-proofs p entries views proofs nonce env)
                   (ep-envelope-verify-entries p entries views proofs nonce env)))
   :hints (("Goal" :induct (ep-concrete-a7-device-verify-agrees p entries views proofs nonce env)
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-concrete-a7-device-verify-agrees a7-verify-plugin-proofs
                           ep-envelope-verify-entries ep-envelope-verify mm-failp))))))

(defun ep-concrete-a7-dispatch-agrees (registry issuers request presentation)
  (let* ((entries (a7-req-plugins request))
         (parsed (a7-parse-presentation presentation issuers request))
         (ph (a7-presentation-header request))
         (statements (a7-verifier-statements issuers request parsed)))
    (and (implies (equal (a7-validate-request request issuers) :valid)
                  (ep-concrete-a7-device-request-agrees registry issuers entries))
         (implies (and (equal (a7-validate-request request issuers) :valid)
                       (not (mm-failp (ep-envelope-check-entries registry issuers entries)))
                       (not (eq parsed :invalid)) (not (mm-failp ph))
                       (not (mm-failp (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request ph)))
                       (not (mm-failp statements)))
                  (ep-concrete-a7-device-verify-agrees 0 entries (nth 1 statements) (nth 1 parsed)
                                                        (a7-req-nonce request) (nth 0 statements))))))

(defthm ep-concrete-a7-presentation-same-result
  (implies (ep-concrete-a7-dispatch-agrees registry issuers request presentation)
           (equal (a7-verify-presentation registry issuers request presentation)
                  (ep-verify-presentation registry issuers request presentation)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-concrete-a7-dispatch-agrees ep-concrete-a7-request-dispatch ep-concrete-a7-plugin-dispatch
                          a7-verify-presentation a7-verifier-check-request ep-verify-presentation a7-validate-request
                          mm-failp (:executable-counterpart equal))))))

(defthm ep-public-presentation-accepts-iff-concrete-a7
  (implies (and (ep-concrete-a7-dispatch-agrees registry issuers request presentation)
                (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation))
           (iff (ep-public-presentation-accepts sha shake registry issuers request presentation)
                (not (mm-failp (a7-verify-presentation registry issuers request presentation)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-concrete-a7-presentation-same-result ep-public-presentation-accepts-iff-concrete)
           :in-theory (theory 'minimal-theory))))

(local
 (defthm ep-concrete-plugin-prefix-hashes-at
   (implies (and (ep-concrete-plugin-prefix-hashes-agree sha shake request parsed statements n)
                 (natp n) (natp p) (< p n))
            (ep-concrete-plugin-hashes-agree sha shake request parsed statements p))
   :rule-classes nil
   :hints (("Goal" :induct (ep-concrete-plugin-prefix-hashes-agree sha shake request parsed statements n)
            :in-theory (union-theories (theory 'ground-zero) '(ep-concrete-plugin-prefix-hashes-agree))))))

(local
 (defthm ep-concrete-full-at-accepted-source
   (let ((parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))
     (implies (and (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation)
                   (not (mm-failp (ep-verify-presentation registry issuers request presentation))))
              (and (ep-credential-map-rows-agree sha 0 issuers (nth 0 parsed) request)
                   (ep-concrete-plugin-prefix-hashes-agree sha shake request parsed statements
                                                        (len (a7-req-plugins request))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                          '(ep-concrete-full-verifier-reads-agree ep-verify-presentation
                            mm-failp (:executable-counterpart equal)))))))

(local
 (defthm ep-concrete-selected-device-hashes-agree
   (let ((parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))
     (ep-concrete-plugin-terms
      (implies (and (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation)
                    (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                    (ep-public-device-slot-registered-p issuers request p))
               (ep-concrete-device-hashes-agree sha shake ec view params proof bits))))
   :rule-classes nil
   :hints (("Goal" :use (ep-concrete-full-at-accepted-source ep-presentation-device-output
                         (:instance ep-concrete-plugin-prefix-hashes-at
                                    (parsed (a7-parse-presentation presentation issuers request))
                                    (statements (a7-verifier-statements issuers request
                                                 (a7-parse-presentation presentation issuers request)))
                                    (n (len (a7-req-plugins request)))))
            :in-theory (union-theories (theory 'minimal-theory)
                         '(ep-public-device-slot-registered-p ep-concrete-plugin-hashes-agree natp (:type-prescription len)))))))

(defmacro ep-concrete-original-plugin-terms (body)
  `(let* ((parsed (a7-parse-presentation presentation issuers request))
          (statements (a7-verifier-statements issuers request parsed)))
     (ep-concrete-plugin-terms ,body)))

;; The successful public reader returns the exact unsigned signing input
;; from the original full verifier's designated device plugin.
(defthm ep-public-full-reader-target-at-concrete-source
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed)))
    (ep-concrete-plugin-terms
     (implies (and (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation)
                   (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                   (ep-public-device-slot-registered-p issuers request p))
              (equal (ep-public-full-reader sha shake registry issuers request presentation p)
                     (list (nth 2 (ep-retained-device-inputs issuers request parsed p)))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-presentation-accepts-iff-concrete ep-concrete-full-at-accepted-source
                        ep-concrete-selected-device-hashes-agree ep-presentation-device-output ep-presentation-acceptance
                        (:instance ep-concrete-device-preparation-agrees
                                   (ec (ep-concrete-original-plugin-terms ec)) (view (ep-concrete-original-plugin-terms view))
                                   (params (ep-concrete-original-plugin-terms params)) (proof (ep-concrete-original-plugin-terms proof))
                                   (bits (ep-concrete-original-plugin-terms bits)))
                        (:instance ep-device-proof-body-checks
                                   (ec (ep-concrete-original-plugin-terms ec)) (view (ep-concrete-original-plugin-terms view))
                                   (params (ep-concrete-original-plugin-terms params)) (proof (ep-concrete-original-plugin-terms proof))
                                   (bits (ep-concrete-original-plugin-terms bits))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-full-reader ep-checked-public-device-operands ep-public-envelope-device-target-at-source
                          ep-read-only-socket-device-target ep-retained-device-inputs
                          ep-public-device-slot-registered-p ep-proof-body-accepted ep-concrete-device-equations-match
                          (:executable-counterpart equal))))))

(defthm ep-public-full-reader-same-concrete-target
  (implies (and (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation)
                (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                (ep-public-device-slot-registered-p issuers request p))
           (equal (ep-public-full-reader sha shake registry issuers request presentation p)
                  (list (car (ep-socket-read-target registry issuers request presentation p)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-full-reader-target-at-concrete-source ep-socket-read-target-of-full-acceptance)
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-device-slot-registered-p car-cons)))))

(defthm ep-public-full-reader-at-concrete-source
  (implies (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation)
           (equal (ep-public-full-reader sha shake registry issuers request presentation p)
                  (if (and (ep-public-device-slot-registered-p issuers request p)
                           (not (mm-failp (ep-verify-presentation registry issuers request presentation))))
                      (list (car (ep-socket-read-target registry issuers request presentation p)))
                    :invalid)))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-full-reader-result ep-public-presentation-accepts-iff-concrete
                        ep-public-full-reader-same-concrete-target)
           :in-theory (theory 'minimal-theory))))

(defthm ep-public-full-reader-at-concrete-a7
  (implies (and (ep-concrete-a7-dispatch-agrees registry issuers request presentation)
                (ep-concrete-full-verifier-reads-agree sha shake registry issuers request presentation))
           (equal (ep-public-full-reader sha shake registry issuers request presentation p)
                  (if (and (ep-public-device-slot-registered-p issuers request p)
                           (not (mm-failp (a7-verify-presentation registry issuers request presentation))))
                      (list (car (ep-socket-read-target registry issuers request presentation p)))
                    :invalid)))
  :rule-classes nil
  :hints (("Goal" :use (ep-concrete-a7-presentation-same-result ep-public-full-reader-at-concrete-source)
           :in-theory (theory 'minimal-theory))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-prepare")

;; A.7.1.6 compares the requested digest to a public SHA value, before
;; parsing the presentation. The credential header itself uses the schema
;; encoding, not this digest.
(defun ep-schema-sha-address (schema)
  (a7-tr* *a7-dst-schema* ("schema" (a7-encode-schema schema))))

(defun ep-public-credentials-ok (sha credentials issuers)
  (if (endp credentials) t
    (let* ((c (car credentials)) (ip (car issuers)) (schema (a7-ip-schema ip))
           (digest (ep-read-only-sha256 sha (ep-schema-sha-address schema))))
      (and (a7-valid-schema schema)
           (equal (a7-creq-issuer-pk c) (a7-ip-pk ip))
           (not (mm-failp digest))
           (equal (a7-creq-schema-digest c) digest)
           (a7-disclose-ok (a7-creq-disclose c) schema -1)
           (ep-public-credentials-ok sha (cdr credentials) (cdr issuers))))))

(defun ep-schema-sha-agrees (sha credentials issuers)
  (if (endp credentials) t
    (and (ep-read-only-sha-agrees sha (ep-schema-sha-address (a7-ip-schema (car issuers))))
         (ep-schema-sha-agrees sha (cdr credentials) (cdr issuers)))))

(defthm ep-public-credentials-ok-at-source
  (implies (ep-schema-sha-agrees sha credentials issuers)
           (equal (ep-public-credentials-ok sha credentials issuers)
                  (a7-credentials-ok credentials issuers)))
  :hints (("Goal" :induct (ep-schema-sha-agrees sha credentials issuers)
           :in-theory (union-theories (theory 'minimal-theory)
            '(ep-public-credentials-ok ep-schema-sha-agrees ep-read-only-sha-agrees
              a7-credentials-ok ep-schema-sha-address a7-schema-digest)))))

(defun ep-public-validate-request (sha request issuers)
  (let ((audience (a7-req-audience request)) (nonce (a7-req-nonce request))
        (credentials (a7-req-credentials request)) (plugins (a7-req-plugins request)))
    (if (and (<= *a7-min-nonce-len* (len nonce)) (<= (len nonce) *a7-max-nonce-len*)
             (<= (len audience) *a7-max-audience-len*)
             (<= 1 (len credentials)) (<= (len credentials) *a7-max-credentials*)
             (<= (len plugins) *a7-max-plugins*) (equal (len issuers) (len credentials))
             (ep-public-credentials-ok sha credentials issuers)
             (a7-plugins-ok plugins nil issuers))
        :valid :invalid)))

(defthm ep-public-validate-request-at-source
  (implies (ep-schema-sha-agrees sha (a7-req-credentials request) issuers)
           (equal (ep-public-validate-request sha request issuers)
                  (a7-validate-request request issuers)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
          '(ep-public-validate-request a7-validate-request ep-public-credentials-ok-at-source)))))

;; One credential in the unchanged A.7.1.8 BBS loop. The check is selected
;; by credential index, including credentials with no attached plugin.
(defun ep-public-bbs-at (sha issuers request parsed ph k)
  (let* ((ip (nth k issuers)) (pc (nth k (nth 0 parsed)))
         (pk (a7-ip-pk ip)) (header (a7-credential-header ip))
         (schema (a7-ip-schema ip)) (proof (a7-pc-bbs-proof pc))
         (values (a7-pc-disclosed pc)) (commitments (a7-pc-commitments pc))
         (types (a7-schema-message-types schema)) (states (a7-disclosure-states request k schema))
         (pr (octets-to-proof proof)))
    (and (not (mm-failp header))
         (ep-provisioned-cd7-guards sha pk proof header ph values commitments types states)
         (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-octets-to-pubkey pk))
         (equal (ep-read-only-xmd-word sha
                  (ep-provisioned-cd7-preimage sha pk proof header ph values commitments types states)
                  (cd7-proof-dst *mm-api-id*) *mm-r*) (nth 10 pr)))))

(defthm ep-public-bbs-at-device
  (implies (ep-public-bbs-at sha issuers request (a7-parse-presentation presentation issuers request)
              (a7-presentation-header request) (a7-pe-credential (nth p (a7-req-plugins request))))
           (ep-check-public-bbs-operands (ep-prepare-public-bbs-operands sha issuers request presentation p)))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
            '(ep-public-bbs-at ep-checked-public-bbs-operands
              ep-provisioned-socket-bbs-check ep-selected-provisioned-challenge-payload)))))

(defun ep-public-all-bbs (sha issuers request parsed ph n)
  (if (zp n) t
    (and (ep-public-all-bbs sha issuers request parsed ph (1- n))
         (ep-public-bbs-at sha issuers request parsed ph (1- n)))))

(defthm ep-public-all-bbs-at
  (implies (and (ep-public-all-bbs sha issuers request parsed ph n)
                (natp k) (natp n) (< k n))
           (ep-public-bbs-at sha issuers request parsed ph k))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-all-bbs sha issuers request parsed ph n)
           :in-theory (union-theories (theory 'ground-zero) '(ep-public-all-bbs)))))

;; Non-device plugins use the registry's verifier, just as in ep-envelope-verify.
;; The selected authentication projection does not use any property of it.
(defun ep-public-plugin-at (sha shake request parsed statements p)
  (let* ((pe (nth p (a7-req-plugins request))) (pid (a7-pe-plugin-id pe))
         (params (a7-pe-params pe)) (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
         (view (nth p (nth 1 statements))) (proof (nth p (nth 1 parsed))))
    (if (equal pid *a7-plugin-id-device-binding*)
        (let ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
          (and (not (eq bits :invalid))
               (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits)))
               (eq (ep-read-only-device-proof-body sha shake ec view params proof bits) :valid)))
      (not (mm-failp (a7-plugin-verify pid ec view params proof))))))

(defun ep-public-all-plugins (sha shake request parsed statements n)
  (if (zp n) t
    (and (ep-public-all-plugins sha shake request parsed statements (1- n))
         (ep-public-plugin-at sha shake request parsed statements (1- n)))))

(defthm ep-public-all-plugins-at
  (implies (and (ep-public-all-plugins sha shake request parsed statements n)
                (natp p) (natp n) (< p n))
           (ep-public-plugin-at sha shake request parsed statements p))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-all-plugins sha shake request parsed statements n)
           :in-theory (union-theories (theory 'ground-zero) '(ep-public-all-plugins)))))

;; The full acceptance event in the read-only public-table model. Keep the
;; original parse, all BBS checks, the entire envelope and all plugin vetoes.
(defun ep-public-presentation-accepts (sha shake registry issuers request presentation)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (ph (a7-presentation-header request))
         (statements (ep-public-verifier-statements sha issuers request parsed))
         (pes (a7-req-plugins request)))
    (and (eq (ep-public-validate-request sha request issuers) :valid)
         (not (mm-failp (ep-envelope-check-entries registry issuers pes)))
         (not (eq parsed :invalid)) (not (mm-failp ph))
         (ep-public-all-bbs sha issuers request parsed ph (len issuers))
         (not (mm-failp statements))
         (ep-public-all-plugins sha shake request parsed statements (len pes)))))

;; The address and target are selected from the same public table world.
;; No equality to the values of the concrete hash functions is required.
(defthm ep-public-full-acceptance-selected-operands
  (let* ((pe (nth p (a7-req-plugins request))) (k (a7-pe-credential pe))
         (bbs (ep-prepare-public-bbs-operands sha issuers request presentation p))
         (device (ep-prepare-public-device-operands sha shake issuers request presentation p)))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp p) (< p (len (a7-req-plugins request)))
                  (natp k) (< k (len issuers))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (ep-check-public-bbs-operands bbs)
                  (equal (ep-check-public-device-operands device) (list (nth 2 (nth 3 device)))))))
  :rule-classes nil
  :hints (("Goal" :use
           ((:instance ep-public-all-bbs-at
              (k (a7-pe-credential (nth p (a7-req-plugins request)))) (n (len issuers))
              (parsed (a7-parse-presentation presentation issuers request)) (ph (a7-presentation-header request)))
            (:instance ep-public-all-plugins-at
              (n (len (a7-req-plugins request))) (parsed (a7-parse-presentation presentation issuers request))
              (statements (ep-public-verifier-statements sha issuers request
                            (a7-parse-presentation presentation issuers request)))))
           :in-theory (union-theories (theory 'ground-zero)
            '(ep-public-presentation-accepts ep-public-bbs-at-device ep-public-plugin-at
              ep-prepare-public-device-operands ep-check-public-device-operands
              ep-read-only-device-proof-body mm-failp (:type-prescription len))))))

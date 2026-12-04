; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-provisioned-domain")

;; The wallet wire carries disclosed octets. Build the actual full envelope
;; with a single SHA table, including credentials without a device plugin.
(defun ep-read-disclosed-scalars (sha ip indexes disclosed)
  (ep-provision-scalars sha disclosed (mm-select (a7-schema-message-types (a7-ip-schema ip)) indexes)))

(defun ep-credential-map-rows-agree (sha k issuers pcs request)
  (declare (xargs :measure (acl2-count issuers)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp issuers) t
    (let* ((ip (car issuers))
           (schema (a7-ip-schema ip))
           (idx (nth 1 (a7-message-indexes request k schema))))
      (and (ep-map-reads-agree sha (a7-pc-disclosed (car pcs)) (mm-select (a7-schema-message-types schema) idx))
           (ep-credential-map-rows-agree sha (+ 1 k) (cdr issuers) (cdr pcs) request)))))

(defun ep-public-verifier-cstmts (sha k issuers pcs request)
  (declare (xargs :measure (acl2-count issuers)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp issuers)
      nil
    (let* ((ip (car issuers))
           (pc (car pcs))
           (indexes (a7-message-indexes request k (a7-ip-schema ip)))
           (c-idx (nth 0 indexes))
           (d-idx (nth 1 indexes))
           (scalars (ep-read-disclosed-scalars sha ip d-idx (a7-pc-disclosed pc))))
      (if (mm-failp scalars)
          scalars
        (let ((cstmt (a7-credential-statement ip d-idx scalars c-idx (a7-pc-commitments pc))))
          (if (mm-failp cstmt)
              cstmt
            (let ((more (ep-public-verifier-cstmts sha (+ 1 k) (cdr issuers) (cdr pcs) request)))
              (if (mm-failp more)
                  more
                (cons cstmt more)))))))))

(defthm ep-public-verifier-cstmts-at-source
  (implies (ep-credential-map-rows-agree sha k issuers pcs request)
           (equal (ep-public-verifier-cstmts sha k issuers pcs request)
                  (a7-verifier-cstmts k issuers pcs request)))
  :hints (("Goal" :induct (ep-credential-map-rows-agree sha k issuers pcs request)
           :in-theory (union-theories (theory 'minimal-theory)
             '(ep-credential-map-rows-agree ep-public-verifier-cstmts a7-verifier-cstmts
               ep-read-disclosed-scalars a7-disclosed-scalars ep-provision-scalars-at-source)))))

(defun ep-public-verifier-statements (sha issuers request parsed)
  (let* ((pcs (nth 0 parsed))
         (cstmts (ep-public-verifier-cstmts sha 0 issuers pcs request)))
    (if (mm-failp cstmts)
        cstmts
      (let ((request-ctx (a7-request-context request)))
        (if (mm-failp request-ctx)
            request-ctx
          (let ((env (a7-envelope-statement request-ctx cstmts)))
            (if (mm-failp env)
                env
              (list env (a7-verifier-views (a7-req-plugins request) issuers pcs request)))))))))

(defthm ep-public-verifier-statements-at-source
  (implies (ep-credential-map-rows-agree sha 0 issuers (nth 0 parsed) request)
           (equal (ep-public-verifier-statements sha issuers request parsed)
                  (a7-verifier-statements issuers request parsed)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
    '(ep-public-verifier-statements a7-verifier-statements ep-public-verifier-cstmts-at-source)))))

(defun ep-public-envelope-device-target (sha shake issuers request presentation p)
  (acl2::b* ((pes (a7-req-plugins request))
             ((unless (and (natp p) (< p (len pes)))) :invalid)
             (pe (nth p pes))
             ((unless (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)) :invalid)
             (parsed (a7-parse-presentation presentation issuers request))
             ((when (eq parsed :invalid)) :invalid)
             (statements (ep-public-verifier-statements sha issuers request parsed))
             ((when (mm-failp statements)) statements)
             (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
             (view (nth p (nth 1 statements)))
             (proof (nth p (nth 1 parsed)))
             (params (a7-pe-params pe))
             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
             ((unless (and (not (eq bits :invalid))
                           (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits)))))
              :invalid)
             (inputs (ep-read-only-prepare-device sha shake ec view params proof bits))
             (checked (ep-device-equations-at-inputs inputs view bits))
             ((unless (eq checked :valid)) checked))
    (list (nth 2 inputs))))

(defthm ep-public-envelope-device-target-at-source
  (implies (ep-credential-map-rows-agree sha 0 issuers
              (nth 0 (a7-parse-presentation presentation issuers request)) request)
           (equal (ep-public-envelope-device-target sha shake issuers request presentation p)
                  (ep-read-only-socket-device-target sha shake issuers request presentation p)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
    '(ep-public-envelope-device-target ep-read-only-socket-device-target ep-public-verifier-statements-at-source)))))

(defun ep-public-envelope-selected-target (sha shake issuers request presentation p)
  (if (and (equal (a7-validate-request request issuers) :valid)
           (ep-provisioned-socket-bbs-check sha issuers request presentation p))
      (ep-public-envelope-device-target sha shake issuers request presentation p)
    :invalid))

;; The exact signed target is computed from the untouched wire presentation.
;; Source correspondence requires finite agreement at the reads actually made.
(defthm ep-public-envelope-selected-target-of-full-acceptance
  (let* ((pes (a7-req-plugins request))
         (parsed (a7-parse-presentation presentation issuers request))
         (inputs (ep-retained-device-inputs issuers request parsed p)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-credential-map-rows-agree sha 0 issuers (nth 0 parsed) request)
                  (ep-selected-setup-agrees sha issuers request presentation p)
                  (ep-original-socket-bbs-read-agrees sha issuers request presentation p)
                  (ep-original-socket-device-read-agrees sha shake issuers request presentation p))
             (equal (ep-public-envelope-selected-target sha shake issuers request presentation p)
                    (list (nth 2 inputs)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-provisioned-socket-target-of-full-acceptance)
           :in-theory (union-theories (theory 'minimal-theory)
             '(ep-public-envelope-selected-target ep-provisioned-socket-target
               ep-public-envelope-device-target-at-source)))))

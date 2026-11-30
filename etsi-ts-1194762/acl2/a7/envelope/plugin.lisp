; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.1.9 (plugin interface and binding): the tuples
; passed to a plugin (Table A.7.1.9-1), view(input), env_digest(env_context), and the plugin
; identifiers of Table A.7.1.9-3. Definitions only.
;
; Representation (see encoding.lisp):
;  - EnvContext:        (nonce env plugin_index) (no request_ctx field: env covers it,
;                       A.7.1.8)
;  - CommittedMessage:  (index value opening commitment)
;  - CommittedInput:    (credential attribute messages)
;  - CommittedView:     (credential attribute indexes commitments)
; "credential is the position k of the credential in the request, attribute is the attribute
; specification" (A.7.1.9).

(in-package "ETSI-CD")

(include-book "schema")

;; EnvContext (A.7.1.9, Table A.7.1.9-1: "an EnvContext tuple (nonce, env, plugin_index)")
(defun a7-env-context (nonce env plugin-index)
  (list nonce env plugin-index))
(defun a7-ec-nonce (ec) (nth 0 ec))
(defun a7-ec-env (ec) (nth 1 ec))
(defun a7-ec-plugin-index (ec) (nth 2 ec))

;; CommittedMessage (index, value, opening, commitment): "the message index j, the scalar
;; message m_j, the opening s_j and the commitment D_j".
(defun a7-cm-index (cm) (nth 0 cm))
(defun a7-cm-value (cm) (nth 1 cm))
(defun a7-cm-opening (cm) (nth 2 cm))
(defun a7-cm-commitment (cm) (nth 3 cm))

;; CommittedInput (credential, attribute, messages)
(defun a7-ci-credential (ci) (nth 0 ci))
(defun a7-ci-attribute (ci) (nth 1 ci))
(defun a7-ci-messages (ci) (nth 2 ci))

;; CommittedView (credential, attribute, indexes, commitments)
(defun a7-cv-credential (cv) (nth 0 cv))
(defun a7-cv-attribute (cv) (nth 1 cv))
(defun a7-cv-indexes (cv) (nth 2 cv))
(defun a7-cv-commitments (cv) (nth 3 cv))

;; "view(input) is the CommittedView of a CommittedInput": the same credential and attribute,
;; the message indexes j and the commitments D_j of its messages, in index order.
(defun a7-cm-indexes (cms)
  (if (endp cms)
      nil
    (cons (a7-cm-index (car cms)) (a7-cm-indexes (cdr cms)))))

(defun a7-cm-commitments (cms)
  (if (endp cms)
      nil
    (cons (a7-cm-commitment (car cms)) (a7-cm-commitments (cdr cms)))))

(defun a7-view (input)
  (list (a7-ci-credential input)
        (a7-ci-attribute input)
        (a7-cm-indexes (a7-ci-messages input))
        (a7-cm-commitments (a7-ci-messages input))))

;; "env_digest(env_context) is SHA256(env_context.env)."
(defun a7-env-digest (ec)
  (a7-sha256 (a7-ec-env ec)))

;; Table A.7.1.9-3: registered plugins (plugin_id values; device binding and dates).
(defconst *a7-plugin-id-device-binding* (mm-ascii "ecdsa-pop/1"))
(defconst *a7-plugin-id-date-range* (mm-ascii "date-range/1"))

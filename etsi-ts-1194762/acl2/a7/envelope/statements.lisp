; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.1.8 (statements): disclosed_scalars,
; credential_statement and envelope_statement. Definitions only.

(in-package "ETSI-CD")

(include-book "request")
(include-book "../../mm/interface")

;; A.7.1.8 disclosed_scalars(issuer_params, d_idx, disclosed_messages)
;;   types = select(schema_message_types(issuer_params.schema), d_idx)
;;   RETURN messages_to_scalars(disclosed_messages, types, api_id)
;; messages_to_scalars is A.6.1.2's (../../mm/messages.lisp), api_id the profile's.

(defun a7-disclosed-scalars (issuer-params d-idx disclosed-messages)
  (let ((types (mm-select (a7-schema-message-types (a7-ip-schema issuer-params)) d-idx)))
    (mm-messages-to-scalars disclosed-messages types *mm-api-id*)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.8 credential_statement(issuer_params, d_idx, scalars, c_idx, commitments)
;;
;;   (pk, schema) = issuer_params; L = Length(schema_message_types(schema))
;;   disclosed = ""
;;   FOR a: disclosed = disclosed || u16(d_idx[a]) || I2OSP(scalars[a], S)
;;   committed = ""; D_octets = ""
;;   FOR b: committed = committed || u16(c_idx[b])
;;          D_octets = D_octets || point_to_octets_E1(commitments[b])
;;   RETURN Tr(DST_CSTMT; "issuer_pk" = pk, "header" = credential_header(issuer_params),
;;             "L" = u16(L), "disclosed" = disclosed, "committed" = committed,
;;             "D" = D_octets)
;;
;; S is the parameter of A.6.2.4, *mm-s-len* = 32 (../../mm/hash.lisp). I2OSP(scalars[a], S) of
;; a scalar that messages_to_scalars returned (canonical); the failure of I2OSP for larger
;; integers is not modelled (as ../../mm/hash.lisp).

(defun a7-disclosed-octets (d-idx scalars)
  (if (endp d-idx)
      nil
    (a7-cat (a7-u16 (car d-idx)) (mm-i2osp (car scalars) *mm-s-len*)
            (a7-disclosed-octets (cdr d-idx) (cdr scalars)))))

(defun a7-committed-octets (c-idx)
  (if (endp c-idx)
      nil
    (a7-cat (a7-u16 (car c-idx)) (a7-committed-octets (cdr c-idx)))))

(defun a7-d-octets (commitments)
  (if (endp commitments)
      nil
    (append (mm-point-to-octets-e1 (car commitments)) (a7-d-octets (cdr commitments)))))

(defun a7-credential-statement (issuer-params d-idx scalars c-idx commitments)
  (let* ((pk (a7-ip-pk issuer-params))
         (schema (a7-ip-schema issuer-params))
         (l (len (a7-schema-message-types schema))))
    (a7-tr* *a7-dst-cstmt*
            ("issuer_pk" pk)
            ("header" (a7-credential-header issuer-params))
            ("L" (a7-u16 l))
            ("disclosed" (a7-disclosed-octets d-idx scalars))
            ("committed" (a7-committed-octets c-idx))
            ("D" (a7-d-octets commitments)))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.8 envelope_statement(request_ctx, cstmts)
;;
;;   fields = (("protocol", FRAMEWORK_ID), ("ctx", request_ctx),
;;             ("n_credentials", u8(Length(cstmts))))
;;   FOR i: fields.append(("credential", cstmts[i]))
;;   RETURN Tr(DST_ENV, fields)

(defun a7-credential-fields (cstmts)
  (if (endp cstmts)
      nil
    (cons (list (mm-ascii "credential") (car cstmts))
          (a7-credential-fields (cdr cstmts)))))

(defun a7-envelope-statement (request-ctx cstmts)
  (a7-tr *a7-dst-env*
         (append (list (list (mm-ascii "protocol") *a7-framework-id*)
                       (list (mm-ascii "ctx") request-ctx)
                       (list (mm-ascii "n_credentials") (a7-u8 (len cstmts))))
                 (a7-credential-fields cstmts))))

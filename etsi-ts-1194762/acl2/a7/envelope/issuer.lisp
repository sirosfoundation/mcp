; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.1.5 (issuer parameters and credentials): the
; attribute handlers, issue and verify_credential (credential_header and scalar_fits are in
; schema.lisp). Definitions only.
;
; Handlers. issue has the parameter "handlers, a table that maps each type_id to its
; attribute handler". The model takes HANDLERS as the list of the type_ids the table maps
; ("handlers[type_id] is NONE" is non-membership) and fixes the handler of each type: the
; handler of TYPE_DATE = "date-packed" is DatePackedEncode (A.7.3.7.2, ../date/encode.lisp),
; as Table A.7.1.9-3 registers it. The device-key type uses IssueDeviceKey (A.7.2.4,
; ../device-binding/issuance.lisp). The handler of every other type_id is the
; unconstrained a7-other-handler-encode.
;
; Sign and Verify are the profile's (A.5.5.2, A.5.5.3; ../../mm/interface.lisp).
; Representation: a credential is (issuer_params signature messages) (A.7.1:
; "a credential is a tuple (issuer_params, signature, messages)").

(in-package "ETSI-CD")

(include-book "../date/encode")
(include-book "../device-binding/issuance")
(include-book "../../mm/interface")

(defun a7-cred-issuer-params (credential) (nth 0 credential))
(defun a7-cred-signature (credential) (nth 1 credential))
(defun a7-cred-messages (credential) (nth 2 credential))

;; The handlers of types without a concrete instance are unconstrained.
(encapsulate
  (((a7-other-handler-encode * * *) => *))
  (local (defun a7-other-handler-encode (type-id spec input)
           (declare (ignore type-id spec input))
           :invalid)))

;; handlers[type_id].encode(spec, input) (Table A.7.1.9-2).
(defun a7-handler-encode (type-id spec input)
  (cond ((equal type-id *dr-type-date*) (dr-date-packed-encode spec input))
        ((equal type-id *ep-device-type-id*) (ep-issue-device-key spec input))
        (t (a7-other-handler-encode type-id spec input))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.5 issue(SK, issuer_params, values)
;;
;;   (pk, schema) = issuer_params
;;   IF NOT valid_schema(schema): RETURN INVALID
;;   (id, attributes) = schema
;;   FOR a: IF attributes[a].kind == Scalars AND handlers[attributes[a].type_id] is NONE:
;;            RETURN INVALID
;;   IF Length(values) != Length(attributes): RETURN INVALID
;;   messages = ()
;;   FOR a IN 0 UP TO Length(attributes) - 1
;;     attr = attributes[a]
;;     IF attr.kind == Octets
;;       IF Length(values[a]) > MAX_ATTR_LEN: RETURN INVALID
;;       messages.append(values[a])
;;     ELSE
;;       scalars = handlers[attr.type_id].encode(scalars_spec(attr), values[a])
;;       IF scalars is INVALID OR Length(scalars) != attr.count: RETURN INVALID
;;       FOR i IN 0 UP TO attr.count - 1
;;         IF NOT canonical_scalar(scalars[i]) OR NOT scalar_fits(scalars[i], attr.bits):
;;           RETURN INVALID
;;         messages.append(scalars[i])
;;   signature = Sign(SK, pk, credential_header(issuer_params), messages,
;;                    schema_message_types(schema))
;;   IF signature is INVALID: RETURN INVALID
;;   RETURN (issuer_params, signature, messages)

(defun a7-handlers-present (attributes handlers)
  (if (endp attributes)
      t
    (and (not (and (eq (a7-attr-kind (car attributes)) :scalars)
                   (not (member-equal (a7-attr-type-id (car attributes)) handlers))))
         (a7-handlers-present (cdr attributes) handlers))))

;; The inner FOR loop over the scalars of one attribute.
(defun a7-scalars-ok (scalars bits)
  (if (atom scalars)
      t
    (and (mm-canonical-scalar (car scalars))
         (a7-scalar-fits (car scalars) bits)
         (a7-scalars-ok (cdr scalars) bits))))

;; The second FOR loop: the messages, or :INVALID.
(defun a7-issue-messages (attributes values)
  (if (endp attributes)
      nil
    (let ((attr (car attributes))
          (value (car values)))
      (if (eq (a7-attr-kind attr) :octets)
          (if (> (len value) *a7-max-attr-len*)
              :invalid
            (let ((rest (a7-issue-messages (cdr attributes) (cdr values))))
              (if (eq rest :invalid) :invalid (cons value rest))))
        (let ((scalars (a7-handler-encode (a7-attr-type-id attr) (a7-scalars-spec attr) value)))
          (if (or (eq scalars :invalid)
                  (not (equal (len scalars) (a7-attr-count attr)))
                  (not (a7-scalars-ok scalars (a7-attr-bits attr))))
              :invalid
            (let ((rest (a7-issue-messages (cdr attributes) (cdr values))))
              (if (eq rest :invalid) :invalid (append (take (len scalars) scalars) rest)))))))))

(defun a7-issue (handlers sk issuer-params values)
  (let* ((pk (a7-ip-pk issuer-params))
         (schema (a7-ip-schema issuer-params))
         (attributes (a7-schema-attributes schema)))
    (cond ((not (a7-valid-schema schema)) :invalid)
          ((not (a7-handlers-present attributes handlers)) :invalid)
          ((not (equal (len values) (len attributes))) :invalid)
          (t
           (let ((messages (a7-issue-messages attributes values)))
             (if (eq messages :invalid)
                 :invalid
               (let ((header (a7-credential-header issuer-params)))
                 ;; A failure of credential_header (an ABORT; INVALID is excluded by the
                 ;; valid_schema check) is returned as such.
                 (if (mm-failp header)
                     header
                   (let ((signature (mm-sign sk pk header messages
                                             (a7-schema-message-types schema))))
                     (if (mm-failp signature)
                         signature
                       (list issuer-params signature messages)))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.5 verify_credential(credential)
;;
;;   (issuer_params, signature, messages) = credential; (pk, schema) = issuer_params
;;   IF NOT valid_schema(schema): RETURN INVALID
;;   (id, attributes) = schema; types = schema_message_types(schema)
;;   IF Length(messages) != Length(types): RETURN INVALID
;;   FOR a: (pos, attr, idx) = find_attribute(schema, attributes[a].name)
;;     IF attr.kind == Octets
;;       IF NOT is_octets(messages[idx[0]]) OR Length(messages[idx[0]]) > MAX_ATTR_LEN:
;;         RETURN INVALID
;;     ELSE FOR i: IF NOT canonical_scalar(messages[idx[i]])
;;                    OR NOT scalar_fits(messages[idx[i]], attr.bits): RETURN INVALID
;;   RETURN Verify(pk, signature, credential_header(issuer_params), messages, types)

(defun a7-scalars-at-ok (messages idx bits)
  (if (endp idx)
      t
    (and (mm-canonical-scalar (nth (car idx) messages))
         (a7-scalar-fits (nth (car idx) messages) bits)
         (a7-scalars-at-ok messages (cdr idx) bits))))

(defun a7-verify-credential-loop (attributes schema messages)
  (if (endp attributes)
      t
    (let* ((found (a7-find-attribute schema (a7-attr-name (car attributes))))
           (attr (a7-found-attr found))
           (idx (a7-found-idx found)))
      (and (if (eq (a7-attr-kind attr) :octets)
               (and (mm-octetsp (nth (nth 0 idx) messages))
                    (<= (len (nth (nth 0 idx) messages)) *a7-max-attr-len*))
             (a7-scalars-at-ok messages idx (a7-attr-bits attr)))
           (a7-verify-credential-loop (cdr attributes) schema messages)))))

(defun a7-verify-credential (credential)
  (let* ((issuer-params (a7-cred-issuer-params credential))
         (signature (a7-cred-signature credential))
         (messages (a7-cred-messages credential))
         (pk (a7-ip-pk issuer-params))
         (schema (a7-ip-schema issuer-params))
         (types (a7-schema-message-types schema)))
    (cond ((not (a7-valid-schema schema)) :invalid)
          ((not (equal (len messages) (len types))) :invalid)
          ((not (a7-verify-credential-loop (a7-schema-attributes schema) schema messages))
           :invalid)
          (t (let ((header (a7-credential-header issuer-params)))
               (if (mm-failp header)
                   header
                 (mm-verify pk signature header messages types)))))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.1.4 (the attribute schema) and the parts of A.7.1.5
; that the attribute handlers use: valid_name, message_count, valid_schema, encode_schema,
; schema_digest, find_attribute, schema_message_types, scalars_spec, credential_header and
; scalar_fits. Definitions only.
;
; Representation (see encoding.lisp):
;  - a schema is (id attributes);
;  - an attribute specification is (name kind type_id count bits blind) (A.7.1.4: "Each
;    attribute is a tuple (name, kind, type_id, count, bits, blind)"); the kinds Octets and
;    Scalars of Table A.7.1.4-1 are the keywords :OCTETS and :SCALARS (any other value is an
;    unknown kind, which valid_schema rejects);
;  - the message types OCTETS and SCALAR (A.5.3.2.1) are :OCTETS and :SCALAR, as in
;    ../../mm/messages.lisp;
;  - the issuer parameters (A.7.1.5) are (pk schema).

(in-package "ETSI-CD")

(include-book "encoding")

;; ---------------------------------------------------------------------------------------------
;; Accessors (A.7.1.2: field names as named selectors)

(defun a7-schema-id (schema) (nth 0 schema))
(defun a7-schema-attributes (schema) (nth 1 schema))

(defun a7-attr-name (attr) (nth 0 attr))
(defun a7-attr-kind (attr) (nth 1 attr))
(defun a7-attr-type-id (attr) (nth 2 attr))
(defun a7-attr-count (attr) (nth 3 attr))
(defun a7-attr-bits (attr) (nth 4 attr))
(defun a7-attr-blind (attr) (nth 5 attr))

;; A.7.1.4: "The tuple (type_id, count, bits, blind) of a Scalars attribute attr is its scalars
;; specification, written scalars_spec(attr)."
(defun a7-scalars-spec (attr)
  (list (a7-attr-type-id attr) (a7-attr-count attr) (a7-attr-bits attr) (a7-attr-blind attr)))

(defun a7-spec-type-id (spec) (nth 0 spec))
(defun a7-spec-count (spec) (nth 1 spec))
(defun a7-spec-bits (spec) (nth 2 spec))
(defun a7-spec-blind (spec) (nth 3 spec))

;; A.7.1.5: issuer_params = (pk, schema).
(defun a7-ip-pk (issuer-params) (nth 0 issuer-params))
(defun a7-ip-schema (issuer-params) (nth 1 issuer-params))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.4 valid_name(s): "TRUE if s has 1 to MAX_NAME_LEN octets and every octet is one of a to
;; z, 0 to 9, ., _ or -, and FALSE otherwise." (A name is an octet string, A.7.1.2; the model
;; also requires a true list, its representation of one.)

(defun a7-name-octet-p (o)
  (or (and (integerp o) (<= 97 o) (<= o 122))     ; a to z
      (and (integerp o) (<= 48 o) (<= o 57))      ; 0 to 9
      (equal o 46) (equal o 95) (equal o 45)))    ; . _ -

(defun a7-name-octets-p (s)
  (if (atom s)
      (null s)
    (and (a7-name-octet-p (car s))
         (a7-name-octets-p (cdr s)))))

(defun a7-valid-name (s)
  (and (<= 1 (len s))
       (<= (len s) *a7-max-name-len*)
       (a7-name-octets-p s)))

;; A.7.1.4 message_count(attr): "1 for an Octets attribute and attr.count for a Scalars
;; attribute".
(defun a7-message-count (attr)
  (if (eq (a7-attr-kind attr) :octets)
      1
    (a7-attr-count attr)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.4 valid_schema(schema)
;;
;;   (id, attributes) = schema; n = Length(attributes)
;;   IF NOT valid_name(id) OR n < 1 OR n > MAX_SCHEMA_ATTRIBUTES: RETURN FALSE
;;   L = 0
;;   FOR a IN 0 UP TO n - 1
;;     attr = attributes[a]
;;     IF NOT valid_name(attr.name): RETURN FALSE
;;     FOR b IN 0 UP TO a - 1: IF attributes[b].name == attr.name: RETURN FALSE
;;     IF attr.kind == Scalars
;;       IF NOT valid_name(attr.type_id) OR attr.count < 1 OR attr.count > MAX_MESSAGES
;;          OR attr.bits < 1 OR attr.bits > 255 OR attr.blind != 0: RETURN FALSE
;;     ELSE IF attr.kind != Octets OR attr.type_id != NONE
;;             OR attr.count != NONE OR attr.bits != NONE
;;             OR attr.blind != NONE: RETURN FALSE
;;     L = L + message_count(attr)
;;   IF L > MAX_MESSAGES: RETURN FALSE
;;   RETURN TRUE
;;
;; The loop is a7-valid-schema-loop over the attributes, with PREV the names of
;; attributes[0..a-1] (the inner FOR loop) and L the running sum; it returns the final L, or
;; NIL where the text returns FALSE. count and bits are integers (fields of the tuple); the
;; model requires integers. The check that the fields other than name of an Octets attribute
;; are NONE is Table A.7.1.4-1's.

(defun a7-scalars-fields-ok (attr)
  (and (a7-valid-name (a7-attr-type-id attr))
       (integerp (a7-attr-count attr))
       (<= 1 (a7-attr-count attr))
       (<= (a7-attr-count attr) *a7-max-messages*)
       (integerp (a7-attr-bits attr))
       (<= 1 (a7-attr-bits attr))
       (<= (a7-attr-bits attr) 255)
       (equal (a7-attr-blind attr) 0)))

;; "attr.kind != Octets OR attr.type_id != NONE OR attr.count != NONE OR attr.bits != NONE
;; OR attr.blind != NONE" is FALSE.
(defun a7-octets-fields-ok (attr)
  (and (eq (a7-attr-kind attr) :octets)
       (eq (a7-attr-type-id attr) :none)
       (eq (a7-attr-count attr) :none)
       (eq (a7-attr-bits attr) :none)
       (eq (a7-attr-blind attr) :none)))

(defun a7-valid-schema-loop (attributes prev l)
  (if (endp attributes)
      l
    (let ((attr (car attributes)))
      (cond ((not (a7-valid-name (a7-attr-name attr))) nil)
            ((member-equal (a7-attr-name attr) prev) nil)
            ((eq (a7-attr-kind attr) :scalars)
             (if (not (a7-scalars-fields-ok attr))
                 nil
               (a7-valid-schema-loop (cdr attributes)
                                     (append prev (list (a7-attr-name attr)))
                                     (+ l (a7-message-count attr)))))
            ((not (a7-octets-fields-ok attr)) nil)
            (t (a7-valid-schema-loop (cdr attributes)
                                     (append prev (list (a7-attr-name attr)))
                                     (+ l (a7-message-count attr))))))))

(defun a7-valid-schema (schema)
  (let* ((id (a7-schema-id schema))
         (attributes (a7-schema-attributes schema))
         (n (len attributes)))
    (and (a7-valid-name id)
         (<= 1 n)
         (<= n *a7-max-schema-attributes*)
         (true-listp attributes)
         (let ((l (a7-valid-schema-loop attributes nil 0)))
           (and l (<= l *a7-max-messages*)))
         t)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.4 encode_schema(schema)
;;
;;   IF NOT valid_schema(schema): RETURN INVALID
;;   out = var8(id) || u8(Length(attributes))
;;   FOR a: attr = attributes[a]
;;     IF attr.kind == Octets: out = out || var8(attr.name) || u8(0)
;;     ELSE: out = out || var8(attr.name) || u8(1) || var8(attr.type_id)
;;                     || u16(attr.count) || u16(attr.bits) || u8(attr.blind)
;;   RETURN out

(defun a7-encode-attribute (attr)
  (if (eq (a7-attr-kind attr) :octets)
      (a7-cat (a7-var8 (a7-attr-name attr)) (a7-u8 0))
    (a7-cat (a7-var8 (a7-attr-name attr)) (a7-u8 1) (a7-var8 (a7-attr-type-id attr))
            (a7-u16 (a7-attr-count attr)) (a7-u16 (a7-attr-bits attr))
            (a7-u8 (a7-attr-blind attr)))))

(defun a7-encode-attributes (attributes)
  (if (endp attributes)
      nil
    (a7-cat (a7-encode-attribute (car attributes))
            (a7-encode-attributes (cdr attributes)))))

(defun a7-encode-schema (schema)
  (if (not (a7-valid-schema schema))
      :invalid
    (let ((id (a7-schema-id schema))
          (attributes (a7-schema-attributes schema)))
      (a7-cat (a7-var8 id) (a7-u8 (len attributes))
              (a7-encode-attributes attributes)))))

;; A.7.1.4 schema_digest(schema) = SHA256(Tr(DST_SCHEMA; "schema" = encode_schema(schema))),
;; for a schema such that valid_schema(schema) (input condition; its caller validate_request
;; checks it first, A.7.1.6).
(defun a7-schema-digest (schema)
  (a7-sha256 (a7-tr* *a7-dst-schema* ("schema" (a7-encode-schema schema)))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.4 find_attribute(schema, name)
;;
;;   o = 0
;;   FOR a IN 0 UP TO Length(attributes) - 1
;;     n = message_count(attributes[a])
;;     IF attributes[a].name == name
;;       idx = (o, o + 1, ..., o + n - 1)
;;       RETURN (a, attributes[a], idx)
;;     o = o + n
;;   RETURN NONE
;;
;; Result: (pos attr idx), or :NONE.

;; (o, o + 1, ..., o + n - 1): "FOR t IN o UP TO o + n - 1: idx.append(t)".
(defun a7-index-range (o n)
  (if (zp n)
      nil
    (cons o (a7-index-range (+ 1 o) (- n 1)))))

(defun a7-find-attribute-loop (attributes name a o)
  (if (endp attributes)
      :none
    (let ((n (a7-message-count (car attributes))))
      (if (equal (a7-attr-name (car attributes)) name)
          (list a (car attributes) (a7-index-range o n))
        (a7-find-attribute-loop (cdr attributes) name (+ 1 a) (+ o n))))))

(defun a7-find-attribute (schema name)
  (a7-find-attribute-loop (a7-schema-attributes schema) name 0 0))

(defun a7-found-pos (found) (nth 0 found))
(defun a7-found-attr (found) (nth 1 found))
(defun a7-found-idx (found) (nth 2 found))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.4 schema_message_types(schema)
;;
;;   FOR a: IF attributes[a].kind == Octets: message_types.append(OCTETS)
;;          ELSE FOR i IN 1 UP TO attributes[a].count: message_types.append(SCALAR)

(defun a7-repeat-scalar (count)
  (if (zp count)
      nil
    (cons :scalar (a7-repeat-scalar (- count 1)))))

(defun a7-schema-message-types-loop (attributes)
  (if (endp attributes)
      nil
    (append (if (eq (a7-attr-kind (car attributes)) :octets)
                (list :octets)
              (a7-repeat-scalar (a7-attr-count (car attributes))))
            (a7-schema-message-types-loop (cdr attributes)))))

(defun a7-schema-message-types (schema)
  (a7-schema-message-types-loop (a7-schema-attributes schema)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.5 credential_header(issuer_params)
;;
;;   (pk, schema) = issuer_params
;;   L = Length(schema_message_types(schema))
;;   RETURN Tr(DST_HDR; "protocol" = FRAMEWORK_ID, "api_id" = api_id, "L" = u16(L),
;;             "schema" = encode_schema(schema))
;;
;; api_id is the profile's (A.7.1.1, *mm-api-id*).

(defun a7-credential-header (issuer-params)
  (let* ((schema (a7-ip-schema issuer-params))
         (l (len (a7-schema-message-types schema))))
    (a7-tr* *a7-dst-hdr*
            ("protocol" *a7-framework-id*)
            ("api_id" *mm-api-id*)
            ("L" (a7-u16 l))
            ("schema" (a7-encode-schema schema)))))

;; A.7.1.5 scalar_fits(x, bits): "TRUE if the scalar x is less than 2^bits, and FALSE
;; otherwise". x is a scalar and bits an integer by their types; the model returns FALSE
;; outside them.
(defun a7-scalar-fits (x bits)
  (and (integerp x) (natp bits) (< x (expt 2 bits))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; EV-2', part 2: the encodings of the schema, the credential header, the
; request context, the credential statement and env are injective (Annex A clauses A.7.1.4 to
; A.7.1.8), on the model of acl2/a7/envelope/. Part 1 (codec.lisp) has the parser of Tr and (a);
; part 3 (binding.lisp) has (f) and (g).
;
; Statement (the type hypotheses are representation):
;  (b) on valid schemas, equal encode_schema give equal schemas up to the fields other than name
;      of Octets attributes (Table A.7.1.4-1 makes them NONE): equal a7-schema-essence; hence
;      the same
;      schema_message_types, the same find_attribute result (pos, idx) and the same Scalars
;      specification for every name                ev-2-schema, ev-2-schema-consequences;
;      exactly: on valid schemas in tuple normal form (a7-schema-typed-p, a representation
;      hypothesis), equal encode_schema give equal schemas
;                                             ev-2-schema-exact, ev-essence-of-valid-typed;
;  (c) equal credential_header on valid schemas give (b)'s conclusion          ev-2-header;
;  (d) equal request_context (an octet string) give the same audience and, for typed requests
;      (a7-request-typed-p, with 32-octet digests), the same credential requests and plugin
;      entries                                                     ev-2-request-context;
;      request_context is an octet string for typed requests that validate_request accepts,
;      with 96-octet issuer keys (no hypothesis "valid schemas": validate_request checks them,
;      ev-valid-schemas-of-validate-request)
;                                                             ev-2-request-context-defined;
;  (e) equal envelope_statement (not ABORT) give the same request_ctx and credential statements
;      (octet strings); equal credential_statement (not ABORT) give the same public key,
;      header, L, disclosed (index, scalar) pairs, committed indexes and commitments, for
;      typed arguments (ev-cstmt-args-p)                            ev-2-env, ev-2-cstmt.

(in-package "ETSI-CD")

(include-book "codec")
(include-book "verifier")
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))

(local (in-theory (disable a7-cat-list mm-octetsp)))

(local
 (defthm ev-len-of-repeat-scalar
   (equal (len (a7-repeat-scalar n)) (nfix n))))

;; =============================================================================================
;; (b) encode_schema (A.7.1.4)
;; =============================================================================================

;; Statement helper a7-schema-essence: the schema with the fields other than name of
;; its Octets attributes replaced by NONE, every attribute the list of exactly its six fields.
;; Since valid_schema requires those fields to be NONE (Table A.7.1.4-1), encode_schema writes
;; nothing else of an Octets attribute.
(defun a7-attr-essence (attr)
  (if (eq (a7-attr-kind attr) :octets)
      (list (a7-attr-name attr) :octets :none :none :none :none)
    (list (a7-attr-name attr) (a7-attr-kind attr) (a7-attr-type-id attr) (a7-attr-count attr)
          (a7-attr-bits attr) (a7-attr-blind attr))))

(defun a7-attrs-essence (attrs)
  (if (endp attrs)
      nil
    (cons (a7-attr-essence (car attrs)) (a7-attrs-essence (cdr attrs)))))

(defun a7-schema-essence (schema)
  (list (a7-schema-id schema) (a7-attrs-essence (a7-schema-attributes schema))))

;; The validity conditions of one attribute (valid_schema without the uniqueness of names; the
;; Octets fields are NONE, Table A.7.1.4-1).
(defun ev-attr-ok (attr)
  (and (a7-valid-name (a7-attr-name attr))
       (or (a7-octets-fields-ok attr)
           (and (eq (a7-attr-kind attr) :scalars)
                (a7-scalars-fields-ok attr)))))

(defun ev-attrs-ok (attrs)
  (if (endp attrs)
      t
    (and (ev-attr-ok (car attrs))
         (ev-attrs-ok (cdr attrs)))))

(local
 (defthm ev-attrs-ok-of-valid-schema-loop
   (implies (a7-valid-schema-loop attrs prev l)
            (ev-attrs-ok attrs))))

(local
 (defthm ev-valid-schema-loop-value
   (implies (and (a7-valid-schema-loop attrs prev l) (integerp l))
            (equal (a7-valid-schema-loop attrs prev l)
                   (+ l (len (a7-schema-message-types-loop attrs)))))
   :hints (("Goal" :induct (a7-valid-schema-loop attrs prev l)))))

(local
 (defthm ev-name-octets-p-octets
   (implies (a7-name-octets-p s)
            (and (true-listp s)
                 (acl2::unsigned-byte-listp 8 s)))
   :hints (("Goal" :induct (a7-name-octets-p s)
            :in-theory (enable unsigned-byte-p)))))

(local
 (defthm ev-valid-name-facts
   (implies (a7-valid-name s)
            (and (mm-octetsp s)
                 (true-listp s)
                 (consp s)
                 (<= (len s) 64)))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local (in-theory (disable a7-valid-name)))

(local
 (defthm ev-valid-schema-facts
   (implies (a7-valid-schema schema)
            (and (a7-valid-name (a7-schema-id schema))
                 (true-listp (a7-schema-attributes schema))
                 (<= 1 (len (a7-schema-attributes schema)))
                 (<= (len (a7-schema-attributes schema)) 64)
                 (ev-attrs-ok (a7-schema-attributes schema))
                 (<= (len (a7-schema-message-types schema)) 128)))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable a7-schema-message-types)
            :use (:instance ev-valid-schema-loop-value
                            (attrs (a7-schema-attributes schema)) (prev nil) (l 0))))))

(local (in-theory (disable a7-schema-id a7-schema-attributes a7-attr-name a7-attr-kind
                           a7-attr-type-id a7-attr-count a7-attr-bits a7-attr-blind
                           a7-ip-schema a7-ip-pk)))

;; The octets of an attribute and of the attribute list, without failures.
(defun ev-attr-octets (attr)
  (if (eq (a7-attr-kind attr) :octets)
      (append (mm-i2osp (len (a7-attr-name attr)) 1) (a7-attr-name attr) (mm-i2osp 0 1))
    (append (mm-i2osp (len (a7-attr-name attr)) 1) (a7-attr-name attr) (mm-i2osp 1 1)
            (mm-i2osp (len (a7-attr-type-id attr)) 1) (a7-attr-type-id attr)
            (mm-i2osp (a7-attr-count attr) 2) (mm-i2osp (a7-attr-bits attr) 2)
            (mm-i2osp (a7-attr-blind attr) 1))))

(defun ev-attrs-octets (attrs)
  (if (endp attrs)
      nil
    (append (ev-attr-octets (car attrs)) (ev-attrs-octets (cdr attrs)))))

(local
 (defthm ev-encode-attribute-form
   (implies (ev-attr-ok attr)
            (equal (a7-encode-attribute attr) (ev-attr-octets attr)))
   :hints (("Goal" :in-theory (enable a7-cat-list a7-u8 a7-u16 a7-uint)))))

(local
 (defthm ev-true-listp-of-attrs-octets
   (true-listp (ev-attrs-octets attrs))))

(local
 (defthm ev-encode-attributes-form
   (implies (ev-attrs-ok attrs)
            (equal (a7-encode-attributes attrs) (ev-attrs-octets attrs)))
   :hints (("Goal" :in-theory (e/d (a7-cat-list) (ev-attr-octets))))))

;; The parser of encode_schema (not a procedure of the text): (essence rest).
;; The parser of encode_schema (not a procedure of the text): (essence rest).
(defun ev-parse-attribute (x)
  (let* ((ln (mm-os2ip (ev-rd 1 x)))
         (x1 (ev-sk 1 x))
         (name (ev-rd ln x1))
         (x2 (ev-sk ln x1))
         (kind (mm-os2ip (ev-rd 1 x2)))
         (x3 (ev-sk 1 x2)))
    (if (equal kind 0)
        (list (list name :octets :none :none :none :none) x3)
      (let* ((lt (mm-os2ip (ev-rd 1 x3)))
             (x4 (ev-sk 1 x3))
             (tid (ev-rd lt x4))
             (x5 (ev-sk lt x4))
             (x6 (ev-sk 2 x5))
             (x7 (ev-sk 2 x6)))
        (list (list name :scalars tid (mm-os2ip (ev-rd 2 x5)) (mm-os2ip (ev-rd 2 x6))
                    (mm-os2ip (ev-rd 1 x7)))
              (ev-sk 1 x7))))))

(defun ev-parse-attributes (n x)
  (if (zp n)
      (list nil x)
    (let* ((a (ev-parse-attribute x))
           (more (ev-parse-attributes (- n 1) (cadr a))))
      (list (cons (car a) (car more)) (cadr more)))))

(defun ev-parse-schema (x)
  (let* ((lid (mm-os2ip (ev-rd 1 x)))
         (x1 (ev-sk 1 x))
         (id (ev-rd lid x1))
         (x2 (ev-sk lid x1))
         (n (mm-os2ip (ev-rd 1 x2))))
    (list id (car (ev-parse-attributes n (ev-sk 1 x2))))))

(local
 (defthm ev-parse-attribute-of-octets
   (implies (ev-attr-ok attr)
            (equal (ev-parse-attribute (append (ev-attr-octets attr) rest))
                   (list (a7-attr-essence attr) rest)))))

(local (in-theory (disable ev-parse-attribute ev-attr-octets)))

(local
 (defthm ev-parse-attributes-of-octets
   (implies (and (ev-attrs-ok attrs) (equal n (len attrs)))
            (equal (ev-parse-attributes n (append (ev-attrs-octets attrs) rest))
                   (list (a7-attrs-essence attrs) rest)))))

(local
 (defthm ev-len-attrs-bound
   (implies (ev-attrs-ok attrs)
            (<= (len (ev-attrs-octets attrs)) (* 136 (len attrs))))
   :hints (("Goal" :in-theory (enable ev-attr-octets)))))

(local
 (defthm ev-encode-schema-form
   (implies (a7-valid-schema schema)
            (equal (a7-encode-schema schema)
                   (append (mm-i2osp (len (a7-schema-id schema)) 1) (a7-schema-id schema)
                           (mm-i2osp (len (a7-schema-attributes schema)) 1)
                           (ev-attrs-octets (a7-schema-attributes schema)))))
   :hints (("Goal" :in-theory (e/d (a7-cat-list a7-u8 a7-uint) (a7-valid-schema))))))

(defthm ev-parse-schema-of-encode
  (implies (a7-valid-schema schema)
           (equal (ev-parse-schema (a7-encode-schema schema))
                  (a7-schema-essence schema)))
  :hints (("Goal" :use (:instance ev-parse-attributes-of-octets
                                  (attrs (a7-schema-attributes schema))
                                  (n (len (a7-schema-attributes schema)))
                                  (rest nil))
           :in-theory (disable a7-valid-schema a7-encode-schema ev-parse-attributes-of-octets))))

;; EV-2' (b): on valid schemas, equal encode_schema give equal essences.
(defthm ev-2-schema
  (implies (and (a7-valid-schema x1)
                (a7-valid-schema x2)
                (equal (a7-encode-schema x1) (a7-encode-schema x2)))
           (equal (a7-schema-essence x1) (a7-schema-essence x2)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-parse-schema-of-encode (schema x1))
                        (:instance ev-parse-schema-of-encode (schema x2)))
           :in-theory (disable ev-parse-schema-of-encode ev-parse-schema a7-encode-schema
                               a7-valid-schema a7-schema-essence))))

;; ---------------------------------------------------------------------------------------------
;; What the essence determines (A.7.1.4): schema_message_types, find_attribute's position,
;; indexes and attribute essence, and the Scalars specifications.

;; The essence of a result of find_attribute: (pos, essence of attr, idx), or NONE.
(defun ev-found-essence (found)
  (if (eq found :none)
      :none
    (list (a7-found-pos found) (a7-attr-essence (a7-found-attr found)) (a7-found-idx found))))

(local
 (defthm ev-message-types-loop-of-essence
   (equal (a7-schema-message-types-loop (a7-attrs-essence attrs))
          (a7-schema-message-types-loop attrs))
   :hints (("Goal" :in-theory (enable a7-schema-id a7-schema-attributes a7-attr-name a7-attr-kind a7-attr-type-id a7-attr-count a7-attr-bits a7-attr-blind)))))

(defthm ev-message-types-of-essence
  (equal (a7-schema-message-types (a7-schema-essence schema))
         (a7-schema-message-types schema))
  :hints (("Goal" :in-theory (enable a7-schema-attributes))))

(local
 (defthm ev-find-attribute-loop-of-essence
   (equal (a7-find-attribute-loop (a7-attrs-essence attrs) name a o)
          (ev-found-essence (a7-find-attribute-loop attrs name a o)))
   :hints (("Goal" :in-theory (enable a7-schema-id a7-schema-attributes a7-attr-name a7-attr-kind a7-attr-type-id a7-attr-count a7-attr-bits a7-attr-blind)))))

(defthm ev-find-attribute-of-essence
  (equal (a7-find-attribute (a7-schema-essence schema) name)
         (ev-found-essence (a7-find-attribute schema name)))
  :hints (("Goal" :in-theory (enable a7-schema-attributes))))

(defthm ev-scalars-spec-of-essence
  (implies (not (eq (a7-attr-kind attr) :octets))
           (equal (a7-scalars-spec (a7-attr-essence attr))
                  (a7-scalars-spec attr)))
  :hints (("Goal" :in-theory (enable a7-schema-id a7-schema-attributes a7-attr-name a7-attr-kind a7-attr-type-id a7-attr-count a7-attr-bits a7-attr-blind))))

;; EV-2' (b), consequences: equal essences give the same schema_message_types, for every name
;; the same find_attribute result up to the essence of the attribute (so the same position and
;; indexes, and NONE for both or neither), and, for a Scalars attribute, the same scalars
;; specification.
(defthm ev-2-schema-consequences
  (implies (equal (a7-schema-essence x1) (a7-schema-essence x2))
           (and (equal (a7-schema-message-types x1) (a7-schema-message-types x2))
                (equal (ev-found-essence (a7-find-attribute x1 name))
                       (ev-found-essence (a7-find-attribute x2 name)))
                (implies (and (not (eq (a7-find-attribute x1 name) :none))
                              (eq (a7-attr-kind (a7-found-attr (a7-find-attribute x1 name)))
                                  :scalars))
                         (equal (a7-scalars-spec (a7-found-attr (a7-find-attribute x1 name)))
                                (a7-scalars-spec (a7-found-attr (a7-find-attribute x2 name)))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-message-types-of-essence (schema x1))
                        (:instance ev-message-types-of-essence (schema x2))
                        (:instance ev-find-attribute-of-essence (schema x1))
                        (:instance ev-find-attribute-of-essence (schema x2))
                        (:instance ev-scalars-spec-of-essence
                                   (attr (a7-found-attr (a7-find-attribute x1 name))))
                        (:instance ev-scalars-spec-of-essence
                                   (attr (a7-found-attr (a7-find-attribute x2 name)))))
           :in-theory (disable ev-message-types-of-essence ev-find-attribute-of-essence
                               ev-scalars-spec-of-essence a7-schema-essence
                               a7-schema-message-types a7-find-attribute a7-scalars-spec))))

;; =============================================================================================
;; (b) exactly, for schemas in tuple normal form
;; =============================================================================================

;; Statement helper (representation): a schema in tuple normal form, the true list (id
;; attributes) whose attributes are true lists of their six fields (A.7.1.4: "A schema is a
;; tuple (id, attributes)", "Each attribute is a tuple (name, kind, type_id, count, bits,
;; blind)").
(defun a7-attrs-typed-p (attrs)
  (if (atom attrs)
      (null attrs)
    (and (true-listp (car attrs))
         (equal (len (car attrs)) 6)
         (a7-attrs-typed-p (cdr attrs)))))

(defun a7-schema-typed-p (schema)
  (and (true-listp schema)
       (equal (len schema) 2)
       (a7-attrs-typed-p (nth 1 schema))))

(local
 (defthm ev-list-of-six-nths
   (implies (and (true-listp a) (equal (len a) 6))
            (equal (list (nth 0 a) (nth 1 a) (nth 2 a) (nth 3 a) (nth 4 a) (nth 5 a)) a))
   :hints (("Goal" :expand ((nth 0 a) (nth 1 a) (nth 2 a) (nth 3 a) (nth 4 a) (nth 5 a)
                            (len a) (len (cdr a)) (len (cddr a)) (len (cdddr a))
                            (len (cddddr a)) (len (cdr (cddddr a))))))))

(local
 (defthm ev-list-of-two-nths
   (implies (and (true-listp s) (equal (len s) 2))
            (equal (list (nth 0 s) (nth 1 s)) s))
   :hints (("Goal" :expand ((nth 0 s) (nth 1 s) (len s) (len (cdr s)))))))

(local
 (defthm ev-attr-essence-of-ok-typed
   (implies (and (ev-attr-ok a) (true-listp a) (equal (len a) 6))
            (equal (a7-attr-essence a) a))
   :hints (("Goal" :use ev-list-of-six-nths
            :in-theory (e/d (a7-attr-name a7-attr-kind a7-attr-type-id a7-attr-count
                             a7-attr-bits a7-attr-blind a7-octets-fields-ok)
                            (ev-list-of-six-nths))))))

(local
 (defthm ev-attrs-essence-of-ok-typed
   (implies (and (ev-attrs-ok attrs) (a7-attrs-typed-p attrs))
            (equal (a7-attrs-essence attrs) attrs))
   :hints (("Goal" :in-theory (disable ev-attr-ok a7-attr-essence)))))

;; A valid schema in tuple normal form is its own essence (its Octets fields are NONE).
(defthm ev-essence-of-valid-typed
  (implies (and (a7-valid-schema schema) (a7-schema-typed-p schema))
           (equal (a7-schema-essence schema) schema))
  :hints (("Goal" :use (ev-valid-schema-facts
                        (:instance ev-list-of-two-nths (s schema)))
           :in-theory (e/d (a7-schema-id a7-schema-attributes)
                           (a7-valid-schema ev-valid-schema-facts ev-list-of-two-nths)))))

;; EV-2' (b), exact: on valid schemas in tuple normal form, equal encode_schema give equal
;; schemas.
(defthm ev-2-schema-exact
  (implies (and (a7-valid-schema x1)
                (a7-valid-schema x2)
                (a7-schema-typed-p x1)
                (a7-schema-typed-p x2)
                (equal (a7-encode-schema x1) (a7-encode-schema x2)))
           (equal x1 x2))
  :rule-classes nil
  :hints (("Goal" :use (ev-2-schema
                        (:instance ev-essence-of-valid-typed (schema x1))
                        (:instance ev-essence-of-valid-typed (schema x2)))
           :in-theory (disable ev-essence-of-valid-typed a7-valid-schema
                               a7-schema-typed-p a7-encode-schema a7-schema-essence))))

;; =============================================================================================
;; (c) credential_header (A.7.1.5)
;; =============================================================================================

(local
 (defthm ev-octetsp-of-attrs-octets
   (implies (ev-attrs-ok attrs)
            (mm-octetsp (ev-attrs-octets attrs)))
   :hints (("Goal" :in-theory (enable ev-attr-octets)))))

(defthm ev-encode-schema-octets
  (implies (a7-valid-schema schema)
           (and (mm-octetsp (a7-encode-schema schema))
                (true-listp (a7-encode-schema schema))
                (< (len (a7-encode-schema schema)) 9000)))
  :rule-classes ((:rewrite :corollary
                  (implies (a7-valid-schema schema)
                           (and (mm-octetsp (a7-encode-schema schema))
                                (true-listp (a7-encode-schema schema)))))
                 (:linear :corollary
                  (implies (a7-valid-schema schema)
                           (< (len (a7-encode-schema schema)) 9000))))
  :hints (("Goal" :use (:instance ev-len-attrs-bound (attrs (a7-schema-attributes schema)))
           :in-theory (disable ev-len-attrs-bound a7-valid-schema))))

(defthm ev-len-message-types-of-valid
  (implies (a7-valid-schema schema)
           (<= (len (a7-schema-message-types schema)) 128))
  :rule-classes :linear
  :hints (("Goal" :in-theory (disable a7-valid-schema))))

;; The fields of credential_header(issuer_params).
(defun ev-header-fields (issuer-params)
  (let* ((schema (a7-ip-schema issuer-params))
         (l (len (a7-schema-message-types schema))))
    (list (list (mm-ascii "protocol") *a7-framework-id*)
          (list (mm-ascii "api_id") *mm-api-id*)
          (list (mm-ascii "L") (a7-u16 l))
          (list (mm-ascii "schema") (a7-encode-schema schema)))))

(defthm ev-header-is-tr
  (equal (a7-credential-header issuer-params)
         (a7-tr *a7-dst-hdr* (ev-header-fields issuer-params)))
  :hints (("Goal" :in-theory (disable a7-tr))))

(defthm ev-header-fields-ok
  (implies (a7-valid-schema (a7-ip-schema issuer-params))
           (a7-tr-args-ok *a7-dst-hdr* (ev-header-fields issuer-params)))
  :hints (("Goal" :in-theory (e/d (a7-u16 a7-uint)
                                  (a7-valid-schema a7-encode-schema ev-encode-schema-form)))))

;; credential_header of valid issuer parameters is an octet string.
(defthm ev-header-not-fail
  (implies (a7-valid-schema (a7-ip-schema issuer-params))
           (and (not (mm-failp (a7-credential-header issuer-params)))
                (true-listp (a7-credential-header issuer-params))))
  :hints (("Goal" :use ((:instance ev-tr-not-fail-when-ok (dst *a7-dst-hdr*)
                                   (fields (ev-header-fields issuer-params))))
           :in-theory (disable ev-tr-not-fail-when-ok a7-tr ev-header-fields
                               a7-credential-header))))

;; EV-2' (c): equal credential_header on valid schemas give equal essences.
(local
 (defthm ev-header-fields-normal-step
   (implies (equal (ev-normal-fields (ev-header-fields ip1))
                   (ev-normal-fields (ev-header-fields ip2)))
            (equal (true-list-fix (a7-encode-schema (a7-ip-schema ip1)))
                   (true-list-fix (a7-encode-schema (a7-ip-schema ip2)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable a7-encode-schema a7-u16)))))

(defthm ev-2-header
  (implies (and (a7-valid-schema (a7-ip-schema ip1))
                (a7-valid-schema (a7-ip-schema ip2))
                (equal (a7-credential-header ip1) (a7-credential-header ip2)))
           (equal (a7-schema-essence (a7-ip-schema ip1)) (a7-schema-essence (a7-ip-schema ip2))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective (d1 *a7-dst-hdr*) (d2 *a7-dst-hdr*)
                                   (f1 (ev-header-fields ip1)) (f2 (ev-header-fields ip2)))
                        (:instance ev-header-not-fail (issuer-params ip1))
                        ev-header-fields-normal-step
                        (:instance ev-2-schema (x1 (a7-ip-schema ip1)) (x2 (a7-ip-schema ip2))))
           :in-theory (disable a7-tr ev-header-fields ev-header-not-fail a7-valid-schema
                               a7-encode-schema a7-schema-essence))))

;; =============================================================================================
;; From here on the concatenation rules of codec.lisp replace the definitions.
;; =============================================================================================

(local (in-theory (disable ev-encode-schema-form)))
(local (in-theory (disable a7-fail-in mm-failp a7-var8 a7-var16 a7-var32 a7-uint)))

(local
 (defthm ev-failp-when-octetsp
   (implies (mm-octetsp x) (not (mm-failp x)))))

;; =============================================================================================
;; (d) request_context (A.7.1.6 encode_request_body, A.7.1.7)
;; =============================================================================================

;; Normal forms of the parts of a request (octet strings as their true-list-fixes, tuples as the
;; lists of exactly their fields).
(defun ev-normal-names (names)
  (if (endp names)
      nil
    (cons (true-list-fix (car names)) (ev-normal-names (cdr names)))))

(defun ev-normal-creqs (creqs)
  (if (endp creqs)
      nil
    (let ((c (car creqs)))
      (cons (list (true-list-fix (a7-creq-issuer-pk c))
                  (true-list-fix (a7-creq-schema-digest c))
                  (ev-normal-names (a7-creq-disclose c)))
            (ev-normal-creqs (cdr creqs))))))

(defun ev-normal-entries (pes)
  (if (endp pes)
      nil
    (let ((pe (car pes)))
      (cons (list (true-list-fix (a7-pe-plugin-id pe))
                  (a7-pe-credential pe)
                  (true-list-fix (a7-pe-attribute pe))
                  (true-list-fix (a7-pe-params pe)))
            (ev-normal-entries (cdr pes))))))

;; Every schema digest of the credential requests has 32 octets (A.7.1.4: SHA256's output;
;; encode_request_body writes it without a length prefix).
(defun ev-digests-32 (creqs)
  (if (endp creqs)
      t
    (and (equal (len (a7-creq-schema-digest (car creqs))) 32)
         (ev-digests-32 (cdr creqs)))))

;; The parsers of the body (not procedures of the text): each returns (value rest).
(defun ev-parse-names (n x)
  (if (zp n)
      (list nil x)
    (let* ((ln (mm-os2ip (ev-rd 1 x)))
           (x1 (ev-sk 1 x))
           (more (ev-parse-names (- n 1) (ev-sk ln x1))))
      (list (cons (ev-rd ln x1) (car more)) (cadr more)))))

(defun ev-parse-creqs (n x)
  (if (zp n)
      (list nil x)
    (let* ((lp (mm-os2ip (ev-rd 1 x)))
           (x1 (ev-sk 1 x))
           (pk (ev-rd lp x1))
           (x2 (ev-sk lp x1))
           (digest (ev-rd 32 x2))
           (x3 (ev-sk 32 x2))
           (nd (mm-os2ip (ev-rd 1 x3)))
           (names (ev-parse-names nd (ev-sk 1 x3)))
           (more (ev-parse-creqs (- n 1) (cadr names))))
      (list (cons (list pk digest (car names)) (car more)) (cadr more)))))

(defun ev-parse-entries (n x)
  (if (zp n)
      (list nil x)
    (let* ((lp (mm-os2ip (ev-rd 1 x)))
           (x1 (ev-sk 1 x))
           (pid (ev-rd lp x1))
           (x2 (ev-sk lp x1))
           (k (mm-os2ip (ev-rd 1 x2)))
           (x3 (ev-sk 1 x2))
           (la (mm-os2ip (ev-rd 1 x3)))
           (x4 (ev-sk 1 x3))
           (attr (ev-rd la x4))
           (x5 (ev-sk la x4))
           (lpar (mm-os2ip (ev-rd 2 x5)))
           (x6 (ev-sk 2 x5))
           (more (ev-parse-entries (- n 1) (ev-sk lpar x6))))
      (list (cons (list pid k attr (ev-rd lpar x6)) (car more)) (cadr more)))))

(defun ev-parse-body (x)
  (let* ((nc (mm-os2ip (ev-rd 1 x)))
         (creqs (ev-parse-creqs nc (ev-sk 1 x)))
         (x2 (cadr creqs))
         (np (mm-os2ip (ev-rd 1 x2)))
         (pes (ev-parse-entries np (ev-sk 1 x2))))
    (list (car creqs) (car pes))))

(local
 (defthm ev-true-listp-of-encode-names
   (implies (not (mm-failp (a7-encode-names names)))
            (true-listp (a7-encode-names names)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-parse-names-of-encode
   (implies (and (not (mm-failp (a7-encode-names names)))
                 (equal n (len names)))
            (equal (ev-parse-names n (append (a7-encode-names names) rest))
                   (list (ev-normal-names names) rest)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-true-listp-of-encode-creqs
   (implies (not (mm-failp (a7-encode-credential-requests creqs)))
            (true-listp (a7-encode-credential-requests creqs)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-parse-creqs-of-encode
   (implies (and (not (mm-failp (a7-encode-credential-requests creqs)))
                 (ev-digests-32 creqs)
                 (equal n (len creqs)))
            (equal (ev-parse-creqs n (append (a7-encode-credential-requests creqs) rest))
                   (list (ev-normal-creqs creqs) rest)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-true-listp-of-encode-entries
   (implies (not (mm-failp (a7-encode-plugin-entries pes)))
            (true-listp (a7-encode-plugin-entries pes)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-parse-entries-of-encode
   (implies (and (not (mm-failp (a7-encode-plugin-entries pes)))
                 (equal n (len pes)))
            (equal (ev-parse-entries n (append (a7-encode-plugin-entries pes) rest))
                   (list (ev-normal-entries pes) rest)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-parse-names-of-encode-nil
   (implies (and (not (mm-failp (a7-encode-names names)))
                 (equal n (len names)))
            (equal (ev-parse-names n (a7-encode-names names))
                   (list (ev-normal-names names) nil)))
   :hints (("Goal" :use (:instance ev-parse-names-of-encode (rest nil))
            :in-theory (disable ev-parse-names-of-encode ev-parse-names)))))

(local
 (defthm ev-parse-entries-of-encode-nil
   (implies (and (not (mm-failp (a7-encode-plugin-entries pes)))
                 (equal n (len pes)))
            (equal (ev-parse-entries n (a7-encode-plugin-entries pes))
                   (list (ev-normal-entries pes) nil)))
   :hints (("Goal" :use (:instance ev-parse-entries-of-encode (rest nil))
            :in-theory (disable ev-parse-entries-of-encode ev-parse-entries)))))

(local (in-theory (disable ev-parse-names ev-parse-creqs ev-parse-entries)))

(local
 (defthm ev-parse-body-of-encode
   (implies (and (not (mm-failp (a7-encode-request-body request)))
                 (ev-digests-32 (a7-req-credentials request)))
            (equal (ev-parse-body (a7-encode-request-body request))
                   (list (ev-normal-creqs (a7-req-credentials request))
                         (ev-normal-entries (a7-req-plugins request)))))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-true-listp-of-encode-request-body
   (implies (not (mm-failp (a7-encode-request-body request)))
            (true-listp (a7-encode-request-body request)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

;; The fields of request_context(request).
(defun ev-ctx-fields (request)
  (list (list (mm-ascii "protocol") *a7-framework-id*)
        (list (mm-ascii "audience") (a7-req-audience request))
        (list (mm-ascii "body") (a7-encode-request-body request))))

(defthm ev-request-context-is-tr
  (equal (a7-request-context request)
         (a7-tr *a7-dst-ctx* (ev-ctx-fields request)))
  :hints (("Goal" :in-theory (disable a7-tr))))

(local
 (defthm ev-body-not-fail-when-ctx-not-fail
   (implies (not (mm-failp (a7-request-context request)))
            (not (mm-failp (a7-encode-request-body request))))
   :hints (("Goal" :use (:instance ev-fail-in-when-tr-not-fail (dst *a7-dst-ctx*)
                                   (fields (ev-ctx-fields request)))
            :in-theory (disable a7-tr ev-fail-in-when-tr-not-fail a7-encode-request-body)))))

;; Equal request_context (an octet string, not ABORT) give the same audience, credential
;; requests and plugin entries in normal form.
(defthm ev-request-context-normal-injective
  (implies (and (not (mm-failp (a7-request-context r1)))
                (equal (a7-request-context r1) (a7-request-context r2))
                (ev-digests-32 (a7-req-credentials r1))
                (ev-digests-32 (a7-req-credentials r2)))
           (and (equal (true-list-fix (a7-req-audience r1)) (true-list-fix (a7-req-audience r2)))
                (equal (ev-normal-creqs (a7-req-credentials r1))
                       (ev-normal-creqs (a7-req-credentials r2)))
                (equal (ev-normal-entries (a7-req-plugins r1))
                       (ev-normal-entries (a7-req-plugins r2)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective (d1 *a7-dst-ctx*) (d2 *a7-dst-ctx*)
                                   (f1 (ev-ctx-fields r1)) (f2 (ev-ctx-fields r2)))
                        (:instance ev-parse-body-of-encode (request r1))
                        (:instance ev-parse-body-of-encode (request r2))
                        (:instance ev-body-not-fail-when-ctx-not-fail (request r1))
                        (:instance ev-body-not-fail-when-ctx-not-fail (request r2)))
           :in-theory (disable a7-tr a7-request-context ev-parse-body-of-encode ev-parse-body
                               a7-encode-request-body ev-body-not-fail-when-ctx-not-fail))))

;; Statement helper (representation): the fields of the request have the
;; text's types (A.7.1.6): audience, issuer_pk, the names of disclose, plugin_id, attribute and
;; params octet strings; schema_digest an octet string of 32 octets; credential a non-negative
;; integer; credentials, disclose and plugins vectors; each credential request the list of
;; exactly its three fields and each plugin entry of exactly its four.
(defun a7-names-typed-p (names)
  (if (atom names)
      (null names)
    (and (mm-octetsp (car names))
         (a7-names-typed-p (cdr names)))))

(defun a7-creqs-typed-p (creqs)
  (if (atom creqs)
      (null creqs)
    (let ((c (car creqs)))
      (and (true-listp c)
           (equal (len c) 3)
           (mm-octetsp (a7-creq-issuer-pk c))
           (mm-octetsp (a7-creq-schema-digest c))
           (equal (len (a7-creq-schema-digest c)) 32)
           (a7-names-typed-p (a7-creq-disclose c))
           (a7-creqs-typed-p (cdr creqs))))))

(defun a7-entries-typed-p (pes)
  (if (atom pes)
      (null pes)
    (let ((pe (car pes)))
      (and (true-listp pe)
           (equal (len pe) 4)
           (mm-octetsp (a7-pe-plugin-id pe))
           (natp (a7-pe-credential pe))
           (mm-octetsp (a7-pe-attribute pe))
           (mm-octetsp (a7-pe-params pe))
           (a7-entries-typed-p (cdr pes))))))

(defun a7-request-typed-p (request)
  (and (mm-octetsp (a7-req-audience request))
       (a7-creqs-typed-p (a7-req-credentials request))
       (a7-entries-typed-p (a7-req-plugins request))))

(local
 (defthm ev-normal-names-when-typed
   (implies (a7-names-typed-p names)
            (equal (ev-normal-names names) names))))

(local
 (defthm ev-list-of-3
   (implies (and (true-listp c) (equal (len c) 3))
            (equal (list (car c) (nth 1 c) (nth 2 c)) c))
   :hints (("Goal" :expand ((nth 0 c) (nth 1 c) (nth 2 c) (nth 1 (cdr c)) (nth 0 (cddr c)))))))

(local
 (defthm ev-list-of-4
   (implies (and (true-listp c) (equal (len c) 4))
            (equal (list (car c) (nth 1 c) (nth 2 c) (nth 3 c)) c))
   :hints (("Goal" :expand ((nth 0 c) (nth 1 c) (nth 2 c) (nth 3 c) (nth 1 (cdr c))
                            (nth 2 (cdr c)) (nth 1 (cddr c)) (nth 0 (cdddr c))
                            (nth 0 (cddr c)) (nth 0 (cdr c)))))))

(local
 (defthm ev-normal-creqs-when-typed
   (implies (a7-creqs-typed-p creqs)
            (and (equal (ev-normal-creqs creqs) creqs)
                 (ev-digests-32 creqs)))))

(local
 (defthm ev-normal-entries-when-typed
   (implies (a7-entries-typed-p pes)
            (equal (ev-normal-entries pes) pes))))

;; EV-2' (d): equal request_context (an octet string) give the same audience, credential
;; requests and plugin entries, for typed requests (with 32-octet digests).
(defthm ev-2-request-context
  (implies (and (not (mm-failp (a7-request-context r1)))
                (equal (a7-request-context r1) (a7-request-context r2))
                (a7-request-typed-p r1)
                (a7-request-typed-p r2))
           (and (equal (a7-req-audience r1) (a7-req-audience r2))
                (equal (a7-req-credentials r1) (a7-req-credentials r2))
                (equal (a7-req-plugins r1) (a7-req-plugins r2))))
  :rule-classes nil
  :hints (("Goal" :use ev-request-context-normal-injective
           :in-theory (disable a7-request-context ev-request-context-is-tr a7-tr ev-ctx-fields
                               ev-normal-creqs ev-normal-entries ev-normal-names))))

;; ---------------------------------------------------------------------------------------------
;; (d), request_context is defined: for a typed request that validate_request accepts, with valid
;; schemas and issuer keys of 96 octets (A.7.1.5), request_context is an octet string. The
;; limits come from validate_request: audience <= MAX_AUDIENCE_LEN, plugin_id <= MAX_PLUGIN_ID_LEN,
;; params <= MAX_PLUGIN_PARAMS, positions < Length(issuers) <= MAX_CREDENTIALS, and the names of
;; disclose and the plugin attributes found in a valid schema (so at most 64 names of at most 64
;; octets each).

;; Statement helper: every issuer key is an octet string of 96 octets (A.7.1.5).
(defun ev-pks-96-p (issuers)
  (if (endp issuers)
      t
    (and (mm-octetsp (a7-ip-pk (car issuers)))
         (equal (len (a7-ip-pk (car issuers))) 96)
         (ev-pks-96-p (cdr issuers)))))

(local
 (defthm ev-find-loop-facts
   (let ((found (a7-find-attribute-loop attrs name a o)))
     (implies (and (not (eq found :none)) (natp a))
              (and (equal (a7-attr-name (a7-found-attr found)) name)
                   (member-equal (a7-found-attr found) attrs)
                   (natp (a7-found-pos found))
                   (< (a7-found-pos found) (+ a (len attrs))))))
   :rule-classes nil))

(local
 (defthm ev-attr-ok-of-member
   (implies (and (ev-attrs-ok attrs) (member-equal attr attrs))
            (ev-attr-ok attr))))

(local
 (defthm ev-found-name-valid
   (implies (and (not (equal (a7-find-attribute schema name) :none))
                 (a7-valid-schema schema))
            (and (a7-valid-name name)
                 (mm-octetsp name)
                 (<= (len name) 64)))
   :hints (("Goal" :use ((:instance ev-find-loop-facts (attrs (a7-schema-attributes schema))
                                    (a 0) (o 0))
                         (:instance ev-attr-ok-of-member (attrs (a7-schema-attributes schema))
                                    (attr (a7-found-attr (a7-find-attribute-loop
                                                          (a7-schema-attributes schema)
                                                          name 0 0)))))
            :in-theory (e/d (a7-find-attribute) (a7-valid-schema ev-attr-ok-of-member))))))

(local
 (defthm ev-found-pos-natp
   (implies (not (equal (a7-find-attribute schema name) :none))
            (and (integerp (car (a7-find-attribute schema name)))
                 (<= 0 (car (a7-find-attribute schema name)))))
   :hints (("Goal" :use (:instance ev-find-loop-facts (attrs (a7-schema-attributes schema))
                                   (a 0) (o 0))
            :in-theory (enable a7-find-attribute)))))

(local
 (defthm ev-found-pos-bound
   (implies (not (equal (a7-find-attribute schema name) :none))
            (< (car (a7-find-attribute schema name)) (len (a7-schema-attributes schema))))
   :rule-classes :linear
   :hints (("Goal" :use (:instance ev-find-loop-facts (attrs (a7-schema-attributes schema))
                                   (a 0) (o 0))
            :in-theory (enable a7-find-attribute)))))

;; Every name of disclose is a valid name, and there are at most 64 of them.
(defun ev-names-valid-p (names)
  (if (endp names)
      t
    (and (a7-valid-name (car names))
         (ev-names-valid-p (cdr names)))))

(local
 (defthm ev-disclose-ok-facts
   (implies (and (a7-disclose-ok d schema last)
                 (a7-valid-schema schema)
                 (integerp last)
                 (< last (len (a7-schema-attributes schema))))
            (and (ev-names-valid-p d)
                 (<= (len d) (- (len (a7-schema-attributes schema)) (+ 1 last)))))
   :hints (("Goal" :induct (a7-disclose-ok d schema last)
            :in-theory (disable a7-valid-schema a7-find-attribute)))))

(local
 (defthm ev-encode-names-ok
   (implies (and (ev-names-valid-p names) (a7-names-typed-p names))
            (and (not (mm-failp (a7-encode-names names)))
                 (mm-octetsp (a7-encode-names names))
                 (<= (len (a7-encode-names names)) (* 65 (len names)))))
   :rule-classes (:rewrite
                  (:linear :corollary
                   (implies (and (ev-names-valid-p names) (a7-names-typed-p names))
                            (<= (len (a7-encode-names names)) (* 65 (len names))))))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-encode-creqs-ok
   (implies (and (a7-credentials-ok creqs issuers)
                 (a7-creqs-typed-p creqs)
                 (a7-valid-schemas issuers)
                 (ev-pks-96-p issuers))
            (and (not (mm-failp (a7-encode-credential-requests creqs)))
                 (mm-octetsp (a7-encode-credential-requests creqs))
                 (<= (len (a7-encode-credential-requests creqs)) (* 4290 (len creqs)))))
   :rule-classes (:rewrite
                  (:linear :corollary
                   (implies (and (a7-credentials-ok creqs issuers)
                                 (a7-creqs-typed-p creqs)
                                 (a7-valid-schemas issuers)
                                 (ev-pks-96-p issuers))
                            (<= (len (a7-encode-credential-requests creqs))
                                (* 4290 (len creqs))))))
   :hints (("Goal" :induct (a7-credentials-ok creqs issuers)
            :in-theory (e/d (a7-u8 a7-u16 a7-u32) (a7-valid-schema a7-schema-digest)))
           ("Subgoal *1/2" :use (:instance ev-disclose-ok-facts
                                           (d (a7-creq-disclose (car creqs)))
                                           (schema (a7-ip-schema (car issuers)))
                                           (last -1))))))

(local
 (defthm ev-valid-schemas-nth
   (implies (and (a7-valid-schemas issuers) (natp k) (< k (len issuers)))
            (a7-valid-schema (a7-ip-schema (nth k issuers))))
   :hints (("Goal" :in-theory (e/d (nth) (a7-valid-schema))))))

(local
 (defthm ev-encode-entries-ok
   (implies (and (a7-plugins-ok pes prev issuers)
                 (a7-entries-typed-p pes)
                 (a7-valid-schemas issuers)
                 (<= (len issuers) 8))
            (and (not (mm-failp (a7-encode-plugin-entries pes)))
                 (mm-octetsp (a7-encode-plugin-entries pes))
                 (<= (len (a7-encode-plugin-entries pes)) (* 1157 (len pes)))))
   :rule-classes (:rewrite
                  (:linear :corollary
                   (implies (and (a7-plugins-ok pes prev issuers)
                                 (a7-entries-typed-p pes)
                                 (a7-valid-schemas issuers)
                                 (<= (len issuers) 8))
                            (<= (len (a7-encode-plugin-entries pes)) (* 1157 (len pes))))))
   :hints (("Goal" :induct (a7-plugins-ok pes prev issuers)
            :in-theory (e/d (a7-u8 a7-u16 a7-u32) (a7-valid-schema a7-find-attribute)))
           ("Subgoal *1/2" :use (:instance ev-found-name-valid
                                           (schema (a7-ip-schema
                                                    (nth (a7-pe-credential (car pes)) issuers)))
                                           (name (a7-pe-attribute (car pes))))))))

(local
 (defthm ev-octetsp-of-tr-when-ok
   (implies (a7-tr-args-ok dst fields)
            (mm-octetsp (a7-tr dst fields)))
   :hints (("Goal" :induct (a7-tr-fields-ok fields)
            :in-theory (enable a7-tr a7-u8 a7-u32)))))

;; EV-2' (d), the discharge: request_context is an octet string.
;; validate_request checks valid_schema for every issuer schema (A.7.1.6), so the
;; hypothesis "every schema valid" of the statements below follows from validate_request VALID.
(defthm ev-valid-schemas-of-credentials-ok
  (implies (and (a7-credentials-ok creqs issuers)
                (equal (len creqs) (len issuers)))
           (a7-valid-schemas issuers))
  :hints (("Goal" :induct (a7-credentials-ok creqs issuers)
           :in-theory (disable a7-valid-schema a7-schema-digest a7-disclose-ok))))

(defthm ev-valid-schemas-of-validate-request
  (implies (equal (a7-validate-request request issuers) :valid)
           (a7-valid-schemas issuers))
  :hints (("Goal" :use (:instance ev-valid-schemas-of-credentials-ok
                                  (creqs (a7-req-credentials request)))
           :in-theory (disable ev-valid-schemas-of-credentials-ok a7-credentials-ok
                               a7-plugins-ok a7-valid-schemas))))

(local
 (defthm ev-2-request-context-defined-of-valid
  (implies (and (a7-request-typed-p request)
                (equal (a7-validate-request request issuers) :valid)
                (a7-valid-schemas issuers)
                (ev-pks-96-p issuers))
           (and (mm-octetsp (a7-request-context request))
                (not (mm-failp (a7-request-context request)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-octetsp-of-tr-when-ok (dst *a7-dst-ctx*)
                                   (fields (ev-ctx-fields request)))
                        (:instance ev-encode-creqs-ok (creqs (a7-req-credentials request)))
                        (:instance ev-encode-entries-ok (pes (a7-req-plugins request))
                                   (prev nil)))
           :in-theory (e/d (a7-u8 a7-u16 a7-u32 a7-validate-request)
                           (ev-octetsp-of-tr-when-ok ev-encode-creqs-ok ev-encode-entries-ok
                            a7-tr a7-encode-credential-requests a7-encode-plugin-entries
                            a7-credentials-ok a7-plugins-ok a7-request-context))))))

;; EV-2' (d), the discharge, without the hypothesis "every schema valid" (validate_request
;; checks it).
(defthm ev-2-request-context-defined
  (implies (and (a7-request-typed-p request)
                (equal (a7-validate-request request issuers) :valid)
                (ev-pks-96-p issuers))
           (and (mm-octetsp (a7-request-context request))
                (not (mm-failp (a7-request-context request)))))
  :rule-classes nil
  :hints (("Goal" :use (ev-2-request-context-defined-of-valid
                        ev-valid-schemas-of-validate-request)
           :in-theory (theory 'minimal-theory))))

;; =============================================================================================
;; (e) envelope_statement and credential_statement (A.7.1.8)
;; =============================================================================================

(local
 (defthm ev-normal-fields-of-append
   (equal (ev-normal-fields (append a b))
          (append (ev-normal-fields a) (ev-normal-fields b)))))

;; The true-list-fix of every element of a vector.
(defun ev-tlf-list (xs)
  (if (endp xs)
      nil
    (cons (true-list-fix (car xs)) (ev-tlf-list (cdr xs)))))

(local
 (defthm ev-normal-of-credential-fields
   (equal (ev-normal-fields (a7-credential-fields cs))
          (a7-credential-fields (ev-tlf-list cs)))))

(local
 (defthm ev-credential-fields-injective
   (implies (equal (a7-credential-fields (ev-tlf-list a)) (a7-credential-fields (ev-tlf-list b)))
            (equal (ev-tlf-list a) (ev-tlf-list b)))
   :rule-classes nil
   :hints (("Goal" :induct (ev-ind-2 a b)))))

;; The fields of envelope_statement(request_ctx, cstmts).
(defun ev-env-fields (request-ctx cstmts)
  (append (list (list (mm-ascii "protocol") *a7-framework-id*)
                (list (mm-ascii "ctx") request-ctx)
                (list (mm-ascii "n_credentials") (a7-u8 (len cstmts))))
          (a7-credential-fields cstmts)))

(defthm ev-env-is-tr
  (equal (a7-envelope-statement request-ctx cstmts)
         (a7-tr *a7-dst-env* (ev-env-fields request-ctx cstmts)))
  :hints (("Goal" :in-theory (disable a7-tr))))

;; Equal envelope_statement (not ABORT) give the same request_ctx and credential statements up to
;; normal form.
(defthm ev-env-normal-injective
  (implies (and (not (mm-failp (a7-envelope-statement c1 cs1)))
                (equal (a7-envelope-statement c1 cs1) (a7-envelope-statement c2 cs2)))
           (and (equal (true-list-fix c1) (true-list-fix c2))
                (equal (ev-tlf-list cs1) (ev-tlf-list cs2))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective (d1 *a7-dst-env*) (d2 *a7-dst-env*)
                                   (f1 (ev-env-fields c1 cs1)) (f2 (ev-env-fields c2 cs2)))
                        (:instance ev-credential-fields-injective (a cs1) (b cs2)))
           :in-theory (disable a7-tr a7-envelope-statement))))

;; A vector of octet strings.
(defun ev-octets-list-p (xs)
  (if (atom xs)
      (null xs)
    (and (mm-octetsp (car xs))
         (ev-octets-list-p (cdr xs)))))

(local
 (defthm ev-tlf-list-when-octets-list
   (implies (ev-octets-list-p xs)
            (equal (ev-tlf-list xs) xs))))

;; EV-2' (e), env: equal envelope_statement (not ABORT) on octet strings give the same
;; request_ctx and credential statements.
(defthm ev-2-env
  (implies (and (not (mm-failp (a7-envelope-statement c1 cs1)))
                (equal (a7-envelope-statement c1 cs1) (a7-envelope-statement c2 cs2))
                (mm-octetsp c1) (mm-octetsp c2)
                (ev-octets-list-p cs1) (ev-octets-list-p cs2))
           (and (equal c1 c2)
                (equal cs1 cs2)))
  :rule-classes nil
  :hints (("Goal" :use ev-env-normal-injective
           :in-theory (disable a7-envelope-statement))))

;; ---------------------------------------------------------------------------------------------
;; credential_statement

;; Parsers of its disclosed, committed and D fields (not procedures of the text).
(defun ev-parse-disclosed (x)
  (declare (xargs :measure (len x)
                  :hints (("Goal" :in-theory (enable ev-sk)))))
  (if (atom x)
      (list nil nil)
    (let ((more (ev-parse-disclosed (ev-sk 32 (ev-sk 2 x)))))
      (list (cons (mm-os2ip (ev-rd 2 x)) (car more))
            (cons (mm-os2ip (ev-rd 32 (ev-sk 2 x))) (cadr more))))))

(defun ev-parse-committed (x)
  (declare (xargs :measure (len x)
                  :hints (("Goal" :in-theory (enable ev-sk)))))
  (if (atom x)
      nil
    (cons (mm-os2ip (ev-rd 2 x)) (ev-parse-committed (ev-sk 2 x)))))

(defun ev-parse-d (x)
  (declare (xargs :measure (len x)
                  :hints (("Goal" :in-theory (enable ev-sk)))))
  (if (atom x)
      nil
    (cons (mm-octets-to-point-e1 (ev-rd 48 x)) (ev-parse-d (ev-sk 48 x)))))

(local
 (defthm ev-true-listp-of-disclosed-octets
   (implies (not (mm-failp (a7-disclosed-octets d s)))
            (true-listp (a7-disclosed-octets d s)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-true-listp-of-committed-octets
   (implies (not (mm-failp (a7-committed-octets c)))
            (true-listp (a7-committed-octets c)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-parse-disclosed-of-octets
   (implies (and (not (mm-failp (a7-disclosed-octets d s)))
                 (true-listp d) (true-listp s)
                 (mm-valid-scalars s)
                 (equal (len s) (len d)))
            (equal (ev-parse-disclosed (a7-disclosed-octets d s))
                   (list d s)))
   :hints (("Goal" :induct (ev-ind-2 d s)
            :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-parse-committed-of-octets
   (implies (and (not (mm-failp (a7-committed-octets c)))
                 (true-listp c))
            (equal (ev-parse-committed (a7-committed-octets c)) c))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u16 a7-u32)))))

(local
 (defthm ev-true-listp-of-point-to-octets
   (true-listp (mm-point-to-octets-e1 p))
   :hints (("Goal" :use (:instance curve-g1-encode-octets)
            :in-theory (enable acl2::unsigned-byte-listp)))))

(local
 (defthm ev-len-of-point-to-octets
   (equal (len (mm-point-to-octets-e1 p)) 48)
   :hints (("Goal" :in-theory (enable curve-g1-encode-len)))))

(local
 (defthm ev-parse-d-of-octets
   (implies (and (mm-in-g1 cms) (true-listp cms))
            (equal (ev-parse-d (a7-d-octets cms)) cms))
   :hints (("Goal" :in-theory (enable curve-g1-decode-encode)))))

(defthm ev-true-listp-of-d-octets
  (true-listp (a7-d-octets cms)))

;; The fields of credential_statement(issuer_params, d_idx, scalars, c_idx, commitments).
(defun ev-cstmt-fields (issuer-params d-idx scalars c-idx commitments)
  (let ((l (len (a7-schema-message-types (a7-ip-schema issuer-params)))))
    (list (list (mm-ascii "issuer_pk") (a7-ip-pk issuer-params))
          (list (mm-ascii "header") (a7-credential-header issuer-params))
          (list (mm-ascii "L") (a7-u16 l))
          (list (mm-ascii "disclosed") (a7-disclosed-octets d-idx scalars))
          (list (mm-ascii "committed") (a7-committed-octets c-idx))
          (list (mm-ascii "D") (a7-d-octets commitments)))))

(defthm ev-cstmt-is-tr
  (equal (a7-credential-statement issuer-params d-idx scalars c-idx commitments)
         (a7-tr *a7-dst-cstmt* (ev-cstmt-fields issuer-params d-idx scalars c-idx commitments)))
  :hints (("Goal" :in-theory (e/d (a7-ip-schema a7-ip-pk) (a7-tr a7-credential-header)))))

;; Equal credential statements (not ABORT): the fields up to normal form.
(defthm ev-cstmt-normal-injective
  (implies (and (not (mm-failp (a7-credential-statement ip1 d1 s1 c1 cm1)))
                (equal (a7-credential-statement ip1 d1 s1 c1 cm1)
                       (a7-credential-statement ip2 d2 s2 c2 cm2)))
           (equal (ev-normal-fields (ev-cstmt-fields ip1 d1 s1 c1 cm1))
                  (ev-normal-fields (ev-cstmt-fields ip2 d2 s2 c2 cm2))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective (d1 *a7-dst-cstmt*)
                                   (d2 *a7-dst-cstmt*)
                                   (f1 (ev-cstmt-fields ip1 d1 s1 c1 cm1))
                                   (f2 (ev-cstmt-fields ip2 d2 s2 c2 cm2))))
           :in-theory (disable a7-tr a7-credential-statement ev-cstmt-fields ev-normal-fields))))

;; The field values and normal fields of a credential statement.
(local
 (defthm ev-cstmt-field-values
   (equal (a7-field-values (ev-cstmt-fields ip d s c cm))
          (list (a7-ip-pk ip) (a7-credential-header ip)
                (a7-u16 (len (a7-schema-message-types (a7-ip-schema ip))))
                (a7-disclosed-octets d s) (a7-committed-octets c) (a7-d-octets cm)))
   :hints (("Goal" :in-theory (disable a7-credential-header ev-header-is-tr a7-u16
                                       a7-disclosed-octets a7-committed-octets a7-d-octets
                                       a7-schema-message-types)))))

(local
 (defthm ev-normal-cstmt-fields
   (equal (ev-normal-fields (ev-cstmt-fields ip d s c cm))
          (list (list (mm-ascii "issuer_pk") (true-list-fix (a7-ip-pk ip)))
                (list (mm-ascii "header") (true-list-fix (a7-credential-header ip)))
                (list (mm-ascii "L")
                      (true-list-fix (a7-u16 (len (a7-schema-message-types (a7-ip-schema ip))))))
                (list (mm-ascii "disclosed") (true-list-fix (a7-disclosed-octets d s)))
                (list (mm-ascii "committed") (true-list-fix (a7-committed-octets c)))
                (list (mm-ascii "D") (true-list-fix (a7-d-octets cm)))))
   :hints (("Goal" :in-theory (disable a7-credential-header ev-header-is-tr a7-u16
                                       a7-disclosed-octets a7-committed-octets a7-d-octets
                                       a7-schema-message-types)))))

(local (in-theory (disable ev-cstmt-fields)))

;; A credential statement that does not fail has field values that do not fail.
(defthm ev-cstmt-fields-not-fail
  (implies (not (mm-failp (a7-credential-statement ip d s c cm)))
           (and (not (mm-failp (a7-credential-header ip)))
                (not (mm-failp (a7-u16 (len (a7-schema-message-types (a7-ip-schema ip))))))
                (not (mm-failp (a7-disclosed-octets d s)))
                (not (mm-failp (a7-committed-octets c)))))
  :rule-classes nil
  :hints (("Goal" :use (:instance ev-fail-in-when-tr-not-fail (dst *a7-dst-cstmt*)
                                  (fields (ev-cstmt-fields ip d s c cm)))
           :in-theory (disable a7-tr ev-fail-in-when-tr-not-fail a7-credential-header
                               ev-header-is-tr a7-u16 a7-disclosed-octets a7-committed-octets
                               a7-d-octets a7-schema-message-types))))

(local
 (defthm ev-true-listp-of-header
   (implies (not (mm-failp (a7-credential-header ip)))
            (true-listp (a7-credential-header ip)))
   :hints (("Goal" :in-theory (disable a7-tr ev-header-fields)))))

(local
 (defthm ev-true-listp-of-u16
   (implies (not (mm-failp (a7-u16 x)))
            (true-listp (a7-u16 x)))
   :hints (("Goal" :in-theory (enable a7-u16)))))

;; Statement helper (representation): the arguments of
;; credential_statement have the text's types: pk an octet string; d_idx and c_idx vectors;
;; scalars a vector of canonical scalars of the length of d_idx (as messages_to_scalars returns
;; them); commitments a vector of points of G1 (as octets_to_proof returns them). (Indexes below
;; 2^16 follow from the statement not failing: u16 aborts otherwise.)
(defun ev-cstmt-args-p (issuer-params d-idx scalars c-idx commitments)
  (and (mm-octetsp (a7-ip-pk issuer-params))
       (true-listp d-idx)
       (true-listp scalars)
       (mm-valid-scalars scalars)
       (equal (len scalars) (len d-idx))
       (true-listp c-idx)
       (true-listp commitments)
       (mm-in-g1 commitments)))

(local
 (defthm ev-u16-injective
   (implies (and (not (mm-failp (a7-u16 x))) (not (mm-failp (a7-u16 y)))
                 (equal (a7-u16 x) (a7-u16 y)))
            (equal x y))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-os2ip-of-i2osp (n 2) (x x))
                         (:instance ev-os2ip-of-i2osp (n 2) (x y)))
            :in-theory (e/d (a7-u16 a7-uint) (ev-os2ip-of-i2osp))))))

;; EV-2' (e), credential statement: equal credential_statement (not ABORT) on typed arguments
;; give the same public key, header, L, disclosed indexes and scalars, committed indexes and
;; commitments.
(defthm ev-2-cstmt
  (implies (and (not (mm-failp (a7-credential-statement ip1 d1 s1 c1 cm1)))
                (equal (a7-credential-statement ip1 d1 s1 c1 cm1)
                       (a7-credential-statement ip2 d2 s2 c2 cm2))
                (ev-cstmt-args-p ip1 d1 s1 c1 cm1)
                (ev-cstmt-args-p ip2 d2 s2 c2 cm2))
           (and (equal (a7-ip-pk ip1) (a7-ip-pk ip2))
                (equal (a7-credential-header ip1) (a7-credential-header ip2))
                (equal (len (a7-schema-message-types (a7-ip-schema ip1)))
                       (len (a7-schema-message-types (a7-ip-schema ip2))))
                (equal d1 d2)
                (equal s1 s2)
                (equal c1 c2)
                (equal cm1 cm2)))
  :rule-classes nil
  :hints (("Goal" :use (ev-cstmt-normal-injective
                        (:instance ev-cstmt-fields-not-fail (ip ip1) (d d1) (s s1) (c c1) (cm cm1))
                        (:instance ev-cstmt-fields-not-fail (ip ip2) (d d2) (s s2) (c c2) (cm cm2))
                        (:instance ev-u16-injective
                                   (x (len (a7-schema-message-types (a7-ip-schema ip1))))
                                   (y (len (a7-schema-message-types (a7-ip-schema ip2)))))
                        (:instance ev-parse-disclosed-of-octets (d d1) (s s1))
                        (:instance ev-parse-disclosed-of-octets (d d2) (s s2))
                        (:instance ev-parse-committed-of-octets (c c1))
                        (:instance ev-parse-committed-of-octets (c c2))
                        (:instance ev-parse-d-of-octets (cms cm1))
                        (:instance ev-parse-d-of-octets (cms cm2)))
           :in-theory (disable a7-credential-statement ev-parse-disclosed-of-octets
                               ev-parse-committed-of-octets ev-parse-d-of-octets
                               ev-parse-disclosed ev-parse-committed ev-parse-d
                               a7-disclosed-octets a7-committed-octets a7-d-octets
                               a7-credential-header ev-header-is-tr a7-u16
                               a7-schema-message-types ev-cstmt-is-tr))))

;; The core of (e) that (f) uses (no type hypothesis on the other fields): equal credential
;; statements (not ABORT) whose commitments are vectors of points of G1 have the same header and
;; the same commitments.
(defthm ev-cstmt-binds-header-and-commitments
  (implies (and (not (mm-failp (a7-credential-statement ip1 d1 s1 c1 cm1)))
                (equal (a7-credential-statement ip1 d1 s1 c1 cm1)
                       (a7-credential-statement ip2 d2 s2 c2 cm2))
                (true-listp cm1) (mm-in-g1 cm1)
                (true-listp cm2) (mm-in-g1 cm2))
           (and (equal (a7-credential-header ip1) (a7-credential-header ip2))
                (equal cm1 cm2)))
  :rule-classes nil
  :hints (("Goal" :use (ev-cstmt-normal-injective
                        (:instance ev-cstmt-fields-not-fail (ip ip1) (d d1) (s s1) (c c1) (cm cm1))
                        (:instance ev-cstmt-fields-not-fail (ip ip2) (d d2) (s s2) (c c2) (cm cm2))
                        (:instance ev-parse-d-of-octets (cms cm1))
                        (:instance ev-parse-d-of-octets (cms cm2)))
           :in-theory (disable a7-credential-statement ev-parse-d-of-octets ev-parse-d
                               a7-disclosed-octets a7-committed-octets a7-d-octets
                               a7-credential-header ev-header-is-tr a7-u16
                               a7-schema-message-types ev-cstmt-is-tr))))

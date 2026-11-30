; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clauses A.7.1.6 (request) and A.7.1.7 (request context,
; presentation header): encode_request_body, validate_request, committed_attributes,
; message_indexes, disclosure_states, request_context and presentation_header. Definitions
; only.
;
; Representation (see encoding.lisp):
;  - request = (audience nonce credentials plugins);
;  - a credential request = (issuer_pk schema_digest disclose);
;  - a plugin entry = (plugin_id credential attribute params), credential the position k;
;  - the disclosure states DISCLOSE, COMMIT, HIDE are :DISCLOSE, :COMMIT, :HIDE (as
;    ../../mm/messages.lisp); "subset((x), V)" for a single element is membership.

(in-package "ETSI-CD")

(include-book "plugin")

(defun a7-req-audience (request) (nth 0 request))
(defun a7-req-nonce (request) (nth 1 request))
(defun a7-req-credentials (request) (nth 2 request))
(defun a7-req-plugins (request) (nth 3 request))

(defun a7-creq-issuer-pk (creq) (nth 0 creq))
(defun a7-creq-schema-digest (creq) (nth 1 creq))
(defun a7-creq-disclose (creq) (nth 2 creq))

(defun a7-pe-plugin-id (pe) (nth 0 pe))
(defun a7-pe-credential (pe) (nth 1 pe))
(defun a7-pe-attribute (pe) (nth 2 pe))
(defun a7-pe-params (pe) (nth 3 pe))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.6 encode_request_body(request)
;;
;;   body = u8(Length(credentials))
;;   FOR k: (issuer_pk, digest, disclose) = credentials[k]
;;     body = body || var8(issuer_pk) || digest || u8(Length(disclose))
;;     FOR d: body = body || var8(disclose[d])
;;   body = body || u8(Length(plugins))
;;   FOR p: (plugin_id, k, attribute, params) = plugins[p]
;;     body = body || var8(plugin_id) || u8(k) || var8(attribute) || var16(params)
;;   RETURN body

(defun a7-encode-names (names)
  (if (endp names)
      nil
    (a7-cat (a7-var8 (car names)) (a7-encode-names (cdr names)))))

(defun a7-encode-credential-requests (creqs)
  (if (endp creqs)
      nil
    (let ((c (car creqs)))
      (a7-cat (a7-var8 (a7-creq-issuer-pk c)) (a7-creq-schema-digest c)
              (a7-u8 (len (a7-creq-disclose c))) (a7-encode-names (a7-creq-disclose c))
              (a7-encode-credential-requests (cdr creqs))))))

(defun a7-encode-plugin-entries (pes)
  (if (endp pes)
      nil
    (let ((pe (car pes)))
      (a7-cat (a7-var8 (a7-pe-plugin-id pe)) (a7-u8 (a7-pe-credential pe))
              (a7-var8 (a7-pe-attribute pe)) (a7-var16 (a7-pe-params pe))
              (a7-encode-plugin-entries (cdr pes))))))

(defun a7-encode-request-body (request)
  (let ((credentials (a7-req-credentials request))
        (plugins (a7-req-plugins request)))
    (a7-cat (a7-u8 (len credentials)) (a7-encode-credential-requests credentials)
            (a7-u8 (len plugins)) (a7-encode-plugin-entries plugins))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.6 validate_request(request, issuers)
;;
;;   IF Length(nonce) < MIN_NONCE_LEN OR Length(nonce) > MAX_NONCE_LEN
;;      OR Length(audience) > MAX_AUDIENCE_LEN
;;      OR Length(credentials) < 1 OR Length(credentials) > MAX_CREDENTIALS
;;      OR Length(plugins) > MAX_PLUGINS OR Length(issuers) != Length(credentials):
;;     RETURN INVALID
;;   FOR k: (issuer_pk, digest, disclose) = credentials[k]; (pk, schema) = issuers[k]
;;     IF NOT valid_schema(schema): RETURN INVALID
;;     IF issuer_pk != pk OR digest != schema_digest(schema): RETURN INVALID
;;     last = -1
;;     FOR d: found = find_attribute(schema, disclose[d]); IF found is NONE: RETURN INVALID
;;       (pos, attr, idx) = found
;;       // Octets attributes only, strictly in schema order
;;       IF attr.kind != Octets OR pos <= last: RETURN INVALID
;;       last = pos
;;   FOR p: (plugin_id, k, attribute, params) = plugins[p]
;;     IF Length(plugin_id) < 1 OR Length(plugin_id) > MAX_PLUGIN_ID_LEN
;;        OR Length(params) > MAX_PLUGIN_PARAMS OR k >= Length(issuers): RETURN INVALID
;;     found = find_attribute(issuers[k].schema, attribute)
;;     IF found is NONE OR found.attr.kind != Scalars: RETURN INVALID
;;     FOR q IN 0 UP TO p - 1
;;       IF plugins[q].plugin_id == plugin_id AND plugins[q].credential == k
;;          AND plugins[q].attribute == attribute: RETURN INVALID
;;   RETURN VALID
;;
;; The valid_schema check gives schema_digest and find_attribute the input they require. k is
;; a position, a non-negative integer by its type;
;; the text checks only k >= Length(issuers), and so does the model.

(defun a7-disclose-ok (disclose schema last)
  (if (endp disclose)
      t
    (let ((found (a7-find-attribute schema (car disclose))))
      (and (not (eq found :none))
           (eq (a7-attr-kind (a7-found-attr found)) :octets)
           (not (<= (a7-found-pos found) last))
           (a7-disclose-ok (cdr disclose) schema (a7-found-pos found))))))

(defun a7-credentials-ok (credentials issuers)
  (if (endp credentials)
      t
    (let ((c (car credentials))
          (ip (car issuers)))
      (and (a7-valid-schema (a7-ip-schema ip))
           (equal (a7-creq-issuer-pk c) (a7-ip-pk ip))
           (equal (a7-creq-schema-digest c) (a7-schema-digest (a7-ip-schema ip)))
           (a7-disclose-ok (a7-creq-disclose c) (a7-ip-schema ip) -1)
           (a7-credentials-ok (cdr credentials) (cdr issuers))))))

;; "FOR q IN 0 UP TO p - 1": PREV holds plugins[0..p-1].
(defun a7-entry-repeated (pe prev)
  (if (endp prev)
      nil
    (or (and (equal (a7-pe-plugin-id (car prev)) (a7-pe-plugin-id pe))
             (equal (a7-pe-credential (car prev)) (a7-pe-credential pe))
             (equal (a7-pe-attribute (car prev)) (a7-pe-attribute pe)))
        (a7-entry-repeated pe (cdr prev)))))

(defun a7-plugins-ok (pes prev issuers)
  (if (endp pes)
      t
    (let* ((pe (car pes))
           (k (a7-pe-credential pe)))
      (and (<= 1 (len (a7-pe-plugin-id pe)))
           (<= (len (a7-pe-plugin-id pe)) *a7-max-plugin-id-len*)
           (<= (len (a7-pe-params pe)) *a7-max-plugin-params*)
           (not (>= k (len issuers)))
           (let ((found (a7-find-attribute (a7-ip-schema (nth k issuers)) (a7-pe-attribute pe))))
             (and (not (eq found :none))
                  (eq (a7-attr-kind (a7-found-attr found)) :scalars)))
           (not (a7-entry-repeated pe prev))
           (a7-plugins-ok (cdr pes) (append prev (list pe)) issuers)))))

(defun a7-validate-request (request issuers)
  (let ((audience (a7-req-audience request))
        (nonce (a7-req-nonce request))
        (credentials (a7-req-credentials request))
        (plugins (a7-req-plugins request)))
    (if (and (<= *a7-min-nonce-len* (len nonce))
             (<= (len nonce) *a7-max-nonce-len*)
             (<= (len audience) *a7-max-audience-len*)
             (<= 1 (len credentials))
             (<= (len credentials) *a7-max-credentials*)
             (<= (len plugins) *a7-max-plugins*)
             (equal (len issuers) (len credentials))
             (a7-credentials-ok credentials issuers)
             (a7-plugins-ok plugins nil issuers))
        :valid
      :invalid)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.6 committed_attributes(request, k, schema)
;;
;;   names = ()
;;   FOR a: FOR p: IF request.plugins[p].credential == k
;;                    AND request.plugins[p].attribute == attributes[a].name
;;                    AND disjoint(names, (attributes[a].name)): names.append(attributes[a].name)
;;   RETURN names

(defun a7-committed-attributes-inner (pes k name names)
  (if (endp pes)
      names
    (a7-committed-attributes-inner
     (cdr pes) k name
     (if (and (equal (a7-pe-credential (car pes)) k)
              (equal (a7-pe-attribute (car pes)) name)
              (not (member-equal name names)))
         (append names (list name))
       names))))

(defun a7-committed-attributes-loop (attributes pes k names)
  (if (endp attributes)
      names
    (a7-committed-attributes-loop
     (cdr attributes) pes k
     (a7-committed-attributes-inner pes k (a7-attr-name (car attributes)) names))))

(defun a7-committed-attributes (request k schema)
  (a7-committed-attributes-loop (a7-schema-attributes schema) (a7-req-plugins request) k nil))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.6 message_indexes(request, k, schema)
;;
;;   committed = committed_attributes(request, k, schema); c_idx = (); d_idx = ()
;;   FOR a: (pos, attr, idx) = find_attribute(schema, attributes[a].name)
;;     IF subset((attr.name), committed): c_idx = concat(c_idx, idx)
;;     ELSE IF subset((attr.name), request.credentials[k].disclose): d_idx = concat(d_idx, idx)
;;   RETURN (c_idx, d_idx)

(defun a7-message-indexes-loop (attributes schema committed disclose c-idx d-idx)
  (if (endp attributes)
      (list c-idx d-idx)
    (let* ((found (a7-find-attribute schema (a7-attr-name (car attributes))))
           (attr (a7-found-attr found))
           (idx (a7-found-idx found)))
      (cond ((member-equal (a7-attr-name attr) committed)
             (a7-message-indexes-loop (cdr attributes) schema committed disclose
                                      (append c-idx idx) d-idx))
            ((member-equal (a7-attr-name attr) disclose)
             (a7-message-indexes-loop (cdr attributes) schema committed disclose
                                      c-idx (append d-idx idx)))
            (t (a7-message-indexes-loop (cdr attributes) schema committed disclose
                                        c-idx d-idx))))))

(defun a7-message-indexes (request k schema)
  (a7-message-indexes-loop (a7-schema-attributes schema) schema
                           (a7-committed-attributes request k schema)
                           (a7-creq-disclose (nth k (a7-req-credentials request)))
                           nil nil))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.6 disclosure_states(request, k, schema)
;;
;;   (c_idx, d_idx) = message_indexes(request, k, schema)
;;   L = Length(schema_message_types(schema))
;;   FOR t IN 0 UP TO L - 1
;;     IF subset((t), c_idx): COMMIT  ELSE IF subset((t), d_idx): DISCLOSE  ELSE: HIDE

(defun a7-states-loop (tt l c-idx d-idx)
  (declare (xargs :measure (nfix (- (nfix l) (nfix tt)))))
  (if (or (not (natp tt)) (not (natp l)) (>= tt l))
      nil
    (cons (cond ((member-equal tt c-idx) :commit)
                ((member-equal tt d-idx) :disclose)
                (t :hide))
          (a7-states-loop (+ 1 tt) l c-idx d-idx))))

(defun a7-disclosure-states (request k schema)
  (let ((indexes (a7-message-indexes request k schema)))
    (a7-states-loop 0 (len (a7-schema-message-types schema))
                    (nth 0 indexes) (nth 1 indexes))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.7 request_context(request)
;;   RETURN Tr(DST_CTX; "protocol" = FRAMEWORK_ID, "audience" = request.audience,
;;             "body" = encode_request_body(request))

(defun a7-request-context (request)
  (a7-tr* *a7-dst-ctx*
          ("protocol" *a7-framework-id*)
          ("audience" (a7-req-audience request))
          ("body" (a7-encode-request-body request))))

;; A.7.1.7 presentation_header(request)
;;   request_ctx = request_context(request)
;;   RETURN Tr(DST_PH; "nv" = request.nonce, "ctx" = request_ctx)

(defun a7-presentation-header (request)
  (let ((request-ctx (a7-request-context request)))
    (a7-tr* *a7-dst-ph*
            ("nv" (a7-req-nonce request))
            ("ctx" request-ctx))))

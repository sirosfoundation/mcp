; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; EV-2', part 3: (f) the verifier's env with the plugin index fixes the
; plugin entry, its attribute, its bounds and the commitments of its view (A.7.1.12), and (g) the
; link through the range proof (A.7.3.5, RP-7 (a)). Parts 1 and 2: codec.lisp ((a)) and
; injective.lisp ((b)-(e)).
;
; In words (EV-2'): "Tr and the encodings of the schema, the request, the credential
; statement and env are injective; the header fixes the schema and its message layout; and the
; verifier's env with the plugin index fixes the plugin entry, its attribute, its bounds and the
; commitments of its view."
;
; Statement (the type hypotheses are representation):
;  (f) for two verifier runs (ev-run-ok: validate_request VALID, verifier_statements
;      succeeding; no conjunct "every schema valid", since validate_request checks it:
;      ev-valid-schemas-of-validate-request) on typed requests
;      (a7-request-typed-p) and parses whose commitments are points of G1 (a7-parsed-points-p; ev-parsed-points-of-parse discharges it
;      for parse_presentation's output), with equal env and a plugin index p: the plugin entries
;      p are equal, the views p have the same credential, attribute essence (name, kind and
;      Scalars fields: the attribute is a Scalars attribute, validate_request), indexes and
;      commitments, and date_range_setup gives the same result for both: A.7.3.5's "the
;      attribute name, the bounds and D, which env, plugin_index and params already fix"
;                                                          ev-2-verifier-env-binds-entry;
;  (g) with RP-7 (a), equal challenge inputs give equal SHA256(env); that this means equal env
;      is collision resistance (assumption c) of A.9.3), not a hypothesis
;                                                                      ev-2-range-env-digest.

(in-package "ETSI-CD")

(include-book "injective")
(include-book "../range/binding")

(local (in-theory (disable a7-cat-list a7-fail-in mm-failp a7-var8 a7-var16 a7-var32 a7-uint
                           mm-octetsp)))

;; =============================================================================================
;; (f) two verifier runs with equal env (A.7.1.12 verifier_statements)
;; =============================================================================================

;; Statement helper (representation): the commitments of every parsed
;; credential are a vector of points of G1, as octets_to_proof returns them (discharged for the
;; parse of parse_presentation by ev-parsed-points-of-parse below).
(defun ev-pcs-points-p (pcs)
  (if (endp pcs)
      t
    (and (true-listp (a7-pc-commitments (car pcs)))
         (mm-in-g1 (a7-pc-commitments (car pcs)))
         (ev-pcs-points-p (cdr pcs)))))

(defun a7-parsed-points-p (parsed)
  (ev-pcs-points-p (nth 0 parsed)))

(local
 (defthm ev-in-g1-of-append
   (equal (mm-in-g1 (append a b))
          (and (mm-in-g1 a) (mm-in-g1 b)))))

(local
 (defthm ev-failp-of-cons
   (not (mm-failp (cons a b)))))

(local
 (defthm ev-octets-to-proof-commitments
   (implies (not (equal (octets-to-proof x) :invalid))
            (and (true-listp (nth 8 (octets-to-proof x)))
                 (mm-in-g1 (nth 8 (octets-to-proof x)))))
   :hints (("Goal" :use (:instance cd5-decode-valid (s x))
            :in-theory (e/d (in-g1-is-mm valid-proof-tuple) (octets-to-proof cd5-decode-valid))))))

(local
 (defthm ev-pcs-points-of-parse-credentials
   (implies (not (eq (a7-parse-credentials k issuers request rest) :invalid))
            (ev-pcs-points-p (car (a7-parse-credentials k issuers request rest))))
   :hints (("Goal" :induct (a7-parse-credentials k issuers request rest)
            :in-theory (disable octets-to-proof valid-proof-tuple a7-parse-disclosed
                                a7-read-var32 a7-read-u16 a7-message-indexes)))))

(defthm ev-parsed-points-of-parse
  (implies (not (eq (a7-parse-presentation presentation issuers request) :invalid))
           (a7-parsed-points-p (a7-parse-presentation presentation issuers request)))
  :hints (("Goal" :in-theory (disable a7-parse-credentials a7-parse-plugin-proofs))))

(local
 (defthm ev-points-of-nth-pc
   (implies (ev-pcs-points-p pcs)
            (and (true-listp (a7-pc-commitments (nth k pcs)))
                 (mm-in-g1 (a7-pc-commitments (nth k pcs)))))
   :hints (("Goal" :in-theory (enable nth)))))

;; ---------------------------------------------------------------------------------------------
;; The k-th credential statement and the p-th view of verifier_statements

(local
 (defun ev-cstmts-ind (k j issuers pcs)
   (if (or (zp k) (endp issuers))
       (list k j issuers pcs)
     (ev-cstmts-ind (- k 1) (+ 1 j) (cdr issuers) (cdr pcs)))))

(defthm ev-nth-verifier-cstmts
  (implies (and (not (mm-failp (a7-verifier-cstmts j issuers pcs request)))
                (natp j)
                (natp k)
                (< k (len issuers)))
           (let* ((ip (nth k issuers))
                  (pc (nth k pcs))
                  (indexes (a7-message-indexes request (+ j k) (a7-ip-schema ip)))
                  (scalars (a7-disclosed-scalars ip (nth 1 indexes) (a7-pc-disclosed pc))))
             (equal (nth k (a7-verifier-cstmts j issuers pcs request))
                    (a7-credential-statement ip (nth 1 indexes) scalars (nth 0 indexes)
                                             (a7-pc-commitments pc)))))
  :hints (("Goal" :induct (ev-cstmts-ind k j issuers pcs)
           :expand ((a7-verifier-cstmts j issuers pcs request))
           :in-theory (disable a7-credential-statement a7-disclosed-scalars a7-message-indexes
                               ev-cstmt-is-tr))))

(local
 (defthm ev-true-listp-of-cstmt
   (implies (not (mm-failp (a7-credential-statement ip d s c cm)))
            (true-listp (a7-credential-statement ip d s c cm)))
   :hints (("Goal" :in-theory (disable a7-tr ev-cstmt-fields)))))

(defthm ev-nth-verifier-cstmts-not-fail
  (implies (and (not (mm-failp (a7-verifier-cstmts j issuers pcs request)))
                (natp k)
                (< k (len issuers)))
           (not (mm-failp (nth k (a7-verifier-cstmts j issuers pcs request)))))
  :hints (("Goal" :induct (ev-cstmts-ind k j issuers pcs)
           :expand ((a7-verifier-cstmts j issuers pcs request))
           :in-theory (disable a7-credential-statement a7-disclosed-scalars a7-message-indexes
                               ev-cstmt-is-tr))))

(defthm ev-len-verifier-cstmts
  (implies (not (mm-failp (a7-verifier-cstmts j issuers pcs request)))
           (equal (len (a7-verifier-cstmts j issuers pcs request)) (len issuers)))
  :hints (("Goal" :induct (a7-verifier-cstmts j issuers pcs request)
           :in-theory (disable a7-credential-statement a7-disclosed-scalars a7-message-indexes
                               ev-cstmt-is-tr))))

(local
 (defthm ev-tlf-list-of-verifier-cstmts
   (implies (not (mm-failp (a7-verifier-cstmts j issuers pcs request)))
            (equal (ev-tlf-list (a7-verifier-cstmts j issuers pcs request))
                   (a7-verifier-cstmts j issuers pcs request)))
   :hints (("Goal" :induct (a7-verifier-cstmts j issuers pcs request)
            :in-theory (disable a7-credential-statement a7-disclosed-scalars a7-message-indexes
                                ev-cstmt-is-tr)))))

(local
 (defun ev-views-ind (p pes)
   (if (or (zp p) (endp pes))
       (list p pes)
     (ev-views-ind (- p 1) (cdr pes)))))

;; The view of entry p: (k, attr, idx, view_commitments) of A.7.1.12.
(defun ev-view-of-entry (pe issuers pcs request)
  (let* ((k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (found (a7-find-attribute schema (a7-pe-attribute pe)))
         (c-idx (nth 0 (a7-message-indexes request k schema))))
    (list k (a7-found-attr found) (a7-found-idx found)
          (a7-view-commitments (a7-found-idx found) c-idx (a7-pc-commitments (nth k pcs))))))

(defthm ev-nth-verifier-views
  (implies (and (not (eq (a7-verifier-views pes issuers pcs request) :invalid))
                (natp p)
                (< p (len pes)))
           (equal (nth p (a7-verifier-views pes issuers pcs request))
                  (ev-view-of-entry (nth p pes) issuers pcs request)))
  :hints (("Goal" :induct (ev-views-ind p pes)
           :expand ((a7-verifier-views pes issuers pcs request))
           :in-theory (disable a7-find-attribute a7-message-indexes a7-view-commitments))))

;; ---------------------------------------------------------------------------------------------
;; message_indexes and date_range_setup depend on the schema only through its essence, and on
;; the request only through its credential requests and plugin entries.

(local
 (defthm ev-committed-attributes-loop-of-essence
   (equal (a7-committed-attributes-loop (a7-attrs-essence attrs) pes k names)
          (a7-committed-attributes-loop attrs pes k names))
   :hints (("Goal" :in-theory (enable a7-schema-id a7-schema-attributes a7-attr-name a7-attr-kind a7-attr-type-id a7-attr-count a7-attr-bits a7-attr-blind)))))

(local
 (defthm ev-attr-name-of-essence
   (equal (a7-attr-name (a7-attr-essence attr)) (a7-attr-name attr))))

(local
 (defthm ev-found-idx-of-found-essence
   (equal (a7-found-idx (ev-found-essence f)) (a7-found-idx f))))

(local
 (defthm ev-found-attr-name-of-found-essence
   (equal (a7-attr-name (a7-found-attr (ev-found-essence f)))
          (a7-attr-name (a7-found-attr f)))))

(local
 (defthm ev-car-attrs-essence
   (and (implies (consp attrs)
                 (and (equal (car (a7-attrs-essence attrs)) (a7-attr-essence (car attrs)))
                      (equal (cdr (a7-attrs-essence attrs)) (a7-attrs-essence (cdr attrs)))
                      (consp (a7-attrs-essence attrs))))
        (implies (not (consp attrs))
                 (equal (a7-attrs-essence attrs) nil)))))

(local
 (defthm ev-message-indexes-loop-of-essence
   (equal (a7-message-indexes-loop (a7-attrs-essence attrs) (a7-schema-essence schema)
                                   committed disclose c d)
          (a7-message-indexes-loop attrs schema committed disclose c d))
   :hints (("Goal" :induct (a7-message-indexes-loop attrs schema committed disclose c d)
            :in-theory (disable a7-schema-essence a7-attrs-essence a7-attr-essence
                                ev-found-essence a7-found-attr a7-found-idx a7-attr-name
                                a7-find-attribute)))))

(local
 (defthm ev-attributes-of-schema-essence
   (equal (a7-schema-attributes (a7-schema-essence schema))
          (a7-attrs-essence (a7-schema-attributes schema)))))

(defthm ev-message-indexes-of-essence
  (equal (a7-message-indexes request k (a7-schema-essence schema))
         (a7-message-indexes request k schema))
  :hints (("Goal" :in-theory (disable a7-schema-essence a7-schema-attributes))))

(defthm ev-message-indexes-of-request-parts
  (implies (and (equal (a7-req-plugins r1) (a7-req-plugins r2))
                (equal (a7-req-credentials r1) (a7-req-credentials r2)))
           (equal (equal (a7-message-indexes r1 k schema) (a7-message-indexes r2 k schema))
                  t)))

(defthm ev-date-range-setup-of-essence
  (equal (dr-date-range-setup (a7-attr-essence attr) params)
         (dr-date-range-setup attr params))
  :hints (("Goal" :in-theory (enable a7-attr-kind a7-attr-type-id a7-attr-count a7-attr-bits
                                     a7-attr-blind))))

;; ---------------------------------------------------------------------------------------------
;; The steps of (f)

(local
 (defthm ev-verifier-statements-parts
   (implies (not (mm-failp (a7-verifier-statements iss req parsed)))
            (let ((cs (a7-verifier-cstmts 0 iss (nth 0 parsed) req))
                  (ctx (a7-request-context req)))
              (and (not (mm-failp cs))
                   (not (mm-failp ctx))
                   (not (mm-failp (a7-envelope-statement ctx cs)))
                   (not (eq (a7-verifier-views (a7-req-plugins req) iss (nth 0 parsed) req)
                            :invalid))
                   (equal (nth 0 (a7-verifier-statements iss req parsed))
                          (a7-envelope-statement ctx cs))
                   (equal (nth 1 (a7-verifier-statements iss req parsed))
                          (a7-verifier-views (a7-req-plugins req) iss (nth 0 parsed) req)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable a7-verifier-cstmts a7-request-context
                                       a7-envelope-statement a7-verifier-views
                                       ev-env-is-tr ev-request-context-is-tr a7-tr)))))

(local
 (defthm ev-true-listp-of-request-context
   (implies (not (mm-failp (a7-request-context req)))
            (true-listp (a7-request-context req)))
   :hints (("Goal" :in-theory (disable a7-tr ev-ctx-fields)))))

;; Equal env of two runs: the same request parts and credential statements.
(local
 (defthm ev-runs-same-parts
   (implies (and (not (mm-failp (a7-verifier-statements iss1 req1 parsed1)))
                 (not (mm-failp (a7-verifier-statements iss2 req2 parsed2)))
                 (a7-request-typed-p req1)
                 (a7-request-typed-p req2)
                 (equal (nth 0 (a7-verifier-statements iss1 req1 parsed1))
                        (nth 0 (a7-verifier-statements iss2 req2 parsed2))))
            (and (equal (a7-req-plugins req1) (a7-req-plugins req2))
                 (equal (a7-req-credentials req1) (a7-req-credentials req2))
                 (equal (a7-verifier-cstmts 0 iss1 (nth 0 parsed1) req1)
                        (a7-verifier-cstmts 0 iss2 (nth 0 parsed2) req2))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-verifier-statements-parts (iss iss1) (req req1)
                                    (parsed parsed1))
                         (:instance ev-verifier-statements-parts (iss iss2) (req req2)
                                    (parsed parsed2))
                         (:instance ev-env-normal-injective
                                    (c1 (a7-request-context req1))
                                    (cs1 (a7-verifier-cstmts 0 iss1 (nth 0 parsed1) req1))
                                    (c2 (a7-request-context req2))
                                    (cs2 (a7-verifier-cstmts 0 iss2 (nth 0 parsed2) req2)))
                         (:instance ev-2-request-context (r1 req1) (r2 req2)))
            :in-theory (disable a7-verifier-statements a7-verifier-cstmts a7-request-context
                                a7-envelope-statement a7-verifier-views a7-request-typed-p
                                ev-env-is-tr ev-request-context-is-tr)))))

;; validate_request's checks of the plugin entries, at position p.
(local
 (defun ev-pok-ind (p pes prev)
   (if (or (zp p) (endp pes))
       (list p pes prev)
     (ev-pok-ind (- p 1) (cdr pes) (append prev (list (car pes)))))))

(local
 (defthm ev-plugins-ok-nth
   (implies (and (a7-plugins-ok pes prev issuers)
                 (natp p)
                 (< p (len pes)))
            (let* ((pe (nth p pes))
                   (found (a7-find-attribute (a7-ip-schema (nth (a7-pe-credential pe) issuers))
                                             (a7-pe-attribute pe))))
              (and (not (>= (a7-pe-credential pe) (len issuers)))
                   (not (eq found :none))
                   (eq (a7-attr-kind (a7-found-attr found)) :scalars))))
   :hints (("Goal" :induct (ev-pok-ind p pes prev)
            :in-theory (disable a7-find-attribute)))))

(local
 (defthm ev-entries-typed-nth
   (implies (and (a7-entries-typed-p pes) (natp p) (< p (len pes)))
            (natp (a7-pe-credential (nth p pes))))
   :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthm ev-len-of-credentials-ok
   (implies (equal (a7-validate-request request issuers) :valid)
            (and (equal (len issuers) (len (a7-req-credentials request)))
                 (a7-plugins-ok (a7-req-plugins request) nil issuers)
                 (a7-credentials-ok (a7-req-credentials request) issuers)))
   :rule-classes nil))

;; Equal credential statements at a position k: the same schema essence and commitments.
(local
 (defthm ev-cstmt-k-binds
   (implies (and (not (mm-failp (a7-credential-statement ip1 d1 s1 c1 cm1)))
                 (equal (a7-credential-statement ip1 d1 s1 c1 cm1)
                        (a7-credential-statement ip2 d2 s2 c2 cm2))
                 (a7-valid-schema (a7-ip-schema ip1))
                 (a7-valid-schema (a7-ip-schema ip2))
                 (true-listp cm1) (mm-in-g1 cm1)
                 (true-listp cm2) (mm-in-g1 cm2))
            (and (equal (a7-schema-essence (a7-ip-schema ip1))
                        (a7-schema-essence (a7-ip-schema ip2)))
                 (equal cm1 cm2)))
   :rule-classes nil
   :hints (("Goal" :use (ev-cstmt-binds-header-and-commitments ev-2-header)
            :in-theory (disable a7-credential-statement a7-credential-header a7-valid-schema
                                a7-schema-essence ev-cstmt-is-tr ev-header-is-tr)))))

(local
 (defthm ev-valid-schemas-nth
   (implies (and (a7-valid-schemas issuers) (natp k) (< k (len issuers)))
            (a7-valid-schema (a7-ip-schema (nth k issuers))))
   :hints (("Goal" :in-theory (e/d (nth) (a7-valid-schema))))))

;; The view of an entry is determined by the entry, the request's plugin entries and credential
;; requests, the essence of the credential's schema and the commitments of its parse.
(local
 (defthm ev-view-of-entry-binds
   (let ((k (a7-pe-credential pe))
         (v1 (ev-view-of-entry pe is1 pcs1 r1))
         (v2 (ev-view-of-entry pe is2 pcs2 r2)))
     (implies (and (equal (a7-req-plugins r1) (a7-req-plugins r2))
                   (equal (a7-req-credentials r1) (a7-req-credentials r2))
                   (equal (a7-schema-essence (a7-ip-schema (nth k is1)))
                          (a7-schema-essence (a7-ip-schema (nth k is2))))
                   (equal (a7-pc-commitments (nth k pcs1)) (a7-pc-commitments (nth k pcs2))))
              (and (equal (a7-cv-credential v1) (a7-cv-credential v2))
                   (equal (a7-attr-essence (a7-cv-attribute v1))
                          (a7-attr-essence (a7-cv-attribute v2)))
                   (equal (a7-cv-indexes v1) (a7-cv-indexes v2))
                   (equal (a7-cv-commitments v1) (a7-cv-commitments v2)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-message-indexes-of-essence (request r1)
                             (k (a7-pe-credential pe))
                             (schema (a7-ip-schema (nth (a7-pe-credential pe) is1))))
                  (:instance ev-message-indexes-of-essence (request r1)
                             (k (a7-pe-credential pe))
                             (schema (a7-ip-schema (nth (a7-pe-credential pe) is2))))
                  (:instance ev-message-indexes-of-request-parts
                             (k (a7-pe-credential pe))
                             (schema (a7-ip-schema (nth (a7-pe-credential pe) is2))))
                  (:instance ev-find-attribute-of-essence
                             (schema (a7-ip-schema (nth (a7-pe-credential pe) is1)))
                             (name (a7-pe-attribute pe)))
                  (:instance ev-find-attribute-of-essence
                             (schema (a7-ip-schema (nth (a7-pe-credential pe) is2)))
                             (name (a7-pe-attribute pe))))
            :in-theory (e/d (ev-view-of-entry)
                            (ev-message-indexes-of-essence ev-find-attribute-of-essence
                             ev-message-indexes-of-request-parts a7-message-indexes
                             a7-find-attribute a7-schema-essence a7-attr-essence
                             a7-view-commitments))))))

;; The entry's credential k is within both issuer lists.
(local
 (defthm ev-f-k
   (let ((k (a7-pe-credential (nth p (a7-req-plugins req1)))))
     (implies (and (ev-run-ok iss1 req1 parsed1)
                   (ev-run-ok iss2 req2 parsed2)
                   (a7-request-typed-p req1)
                   (equal (a7-req-credentials req1) (a7-req-credentials req2))
                   (natp p)
                   (< p (len (a7-req-plugins req1))))
              (and (natp k) (< k (len iss1)) (< k (len iss2)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-len-of-credentials-ok (request req1) (issuers iss1))
                         (:instance ev-len-of-credentials-ok (request req2) (issuers iss2))
                         (:instance ev-plugins-ok-nth (pes (a7-req-plugins req1)) (prev nil)
                                    (issuers iss1))
                         (:instance ev-entries-typed-nth (pes (a7-req-plugins req1))))
            :in-theory (e/d (ev-run-ok a7-request-typed-p)
                            (a7-validate-request a7-verifier-statements a7-plugins-ok
                             a7-credentials-ok a7-find-attribute a7-valid-schemas
                             ev-plugins-ok-nth ev-entries-typed-nth))))))

;; Equal credential statement lists of two runs: at a position k within both issuer lists,
;; the same schema essence and the same commitments.
(local
 (defthm ev-f-cstmt-k
   (let ((pcs1 (nth 0 parsed1))
         (pcs2 (nth 0 parsed2)))
     (implies (and (ev-run-ok iss1 req1 parsed1)
                   (ev-run-ok iss2 req2 parsed2)
                   (a7-parsed-points-p parsed1)
                   (a7-parsed-points-p parsed2)
                   (equal (a7-verifier-cstmts 0 iss1 pcs1 req1)
                          (a7-verifier-cstmts 0 iss2 pcs2 req2))
                   (natp k) (< k (len iss1)) (< k (len iss2)))
              (and (equal (a7-schema-essence (a7-ip-schema (nth k iss1)))
                          (a7-schema-essence (a7-ip-schema (nth k iss2))))
                   (equal (a7-pc-commitments (nth k pcs1))
                          (a7-pc-commitments (nth k pcs2))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-verifier-statements-parts (iss iss1) (req req1) (parsed parsed1))
                  (:instance ev-nth-verifier-cstmts (j 0) (issuers iss1) (pcs (nth 0 parsed1))
                             (request req1))
                  (:instance ev-nth-verifier-cstmts (j 0) (issuers iss2) (pcs (nth 0 parsed2))
                             (request req2))
                  (:instance ev-nth-verifier-cstmts-not-fail (j 0) (issuers iss1)
                             (pcs (nth 0 parsed1)) (request req1))
                  (:instance ev-valid-schemas-of-validate-request (request req1) (issuers iss1))
                  (:instance ev-valid-schemas-of-validate-request (request req2) (issuers iss2))
                  (:instance ev-valid-schemas-nth (issuers iss1))
                  (:instance ev-valid-schemas-nth (issuers iss2))
                  (:instance ev-points-of-nth-pc (pcs (nth 0 parsed1)))
                  (:instance ev-points-of-nth-pc (pcs (nth 0 parsed2)))
                  (:instance ev-cstmt-k-binds
                             (ip1 (nth k iss1))
                             (ip2 (nth k iss2))
                             (d1 (nth 1 (a7-message-indexes req1 k (a7-ip-schema (nth k iss1)))))
                             (d2 (nth 1 (a7-message-indexes req2 k (a7-ip-schema (nth k iss2)))))
                             (c1 (nth 0 (a7-message-indexes req1 k (a7-ip-schema (nth k iss1)))))
                             (c2 (nth 0 (a7-message-indexes req2 k (a7-ip-schema (nth k iss2)))))
                             (s1 (a7-disclosed-scalars
                                  (nth k iss1)
                                  (nth 1 (a7-message-indexes req1 k (a7-ip-schema (nth k iss1))))
                                  (a7-pc-disclosed (nth k (nth 0 parsed1)))))
                             (s2 (a7-disclosed-scalars
                                  (nth k iss2)
                                  (nth 1 (a7-message-indexes req2 k (a7-ip-schema (nth k iss2))))
                                  (a7-pc-disclosed (nth k (nth 0 parsed2)))))
                             (cm1 (a7-pc-commitments (nth k (nth 0 parsed1))))
                             (cm2 (a7-pc-commitments (nth k (nth 0 parsed2))))))
            :in-theory (e/d (ev-run-ok a7-parsed-points-p)
                            (a7-verifier-statements a7-verifier-cstmts a7-credential-statement
                             a7-message-indexes a7-disclosed-scalars a7-validate-request
                             a7-valid-schemas a7-valid-schema a7-schema-essence
                             a7-request-context a7-envelope-statement a7-verifier-views
                             ev-cstmt-is-tr ev-env-is-tr ev-request-context-is-tr a7-tr
                             ev-nth-verifier-cstmts
                             ev-nth-verifier-cstmts-not-fail ev-valid-schemas-nth
                             ev-points-of-nth-pc ev-pcs-points-p))))))

;; The first steps of (f): equal request parts, equal schema essences and commitments for the
;; entry's credential.
(local
 (defthm ev-f-steps
   (let* ((st1 (a7-verifier-statements iss1 req1 parsed1))
          (st2 (a7-verifier-statements iss2 req2 parsed2))
          (k (a7-pe-credential (nth p (a7-req-plugins req1)))))
     (implies (and (ev-run-ok iss1 req1 parsed1)
                   (ev-run-ok iss2 req2 parsed2)
                   (a7-request-typed-p req1)
                   (a7-request-typed-p req2)
                   (a7-parsed-points-p parsed1)
                   (a7-parsed-points-p parsed2)
                   (equal (nth 0 st1) (nth 0 st2))
                   (natp p)
                   (< p (len (a7-req-plugins req1))))
              (and (equal (a7-req-plugins req1) (a7-req-plugins req2))
                   (equal (a7-req-credentials req1) (a7-req-credentials req2))
                   (equal (a7-schema-essence (a7-ip-schema (nth k iss1)))
                          (a7-schema-essence (a7-ip-schema (nth k iss2))))
                   (equal (a7-pc-commitments (nth k (nth 0 parsed1)))
                          (a7-pc-commitments (nth k (nth 0 parsed2)))))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-runs-same-parts
                  ev-f-k
                  (:instance ev-f-cstmt-k (k (a7-pe-credential (nth p (a7-req-plugins req1))))))
            :in-theory (union-theories (theory 'minimal-theory) '(ev-run-ok))))))

;; EV-2' (f): two verifier runs (ev-run-ok) on typed requests and parses whose commitments are
;; points of G1, with equal env, and a plugin index p: equal plugin entries p; the views p have
;; the same credential, the same attribute essence (name, kind and Scalars fields), the same
;; indexes and the same commitments; and date_range_setup gives the same result for both.
(defthm ev-2-verifier-env-binds-entry
  (let* ((st1 (a7-verifier-statements iss1 req1 parsed1))
         (st2 (a7-verifier-statements iss2 req2 parsed2))
         (pe1 (nth p (a7-req-plugins req1)))
         (pe2 (nth p (a7-req-plugins req2)))
         (v1 (nth p (nth 1 st1)))
         (v2 (nth p (nth 1 st2))))
    (implies (and (ev-run-ok iss1 req1 parsed1)
                  (ev-run-ok iss2 req2 parsed2)
                  (a7-request-typed-p req1)
                  (a7-request-typed-p req2)
                  (a7-parsed-points-p parsed1)
                  (a7-parsed-points-p parsed2)
                  (equal (nth 0 st1) (nth 0 st2))
                  (natp p)
                  (< p (len (a7-req-plugins req1))))
             (and (equal pe1 pe2)
                  (equal (a7-cv-credential v1) (a7-cv-credential v2))
                  (equal (a7-attr-essence (a7-cv-attribute v1))
                         (a7-attr-essence (a7-cv-attribute v2)))
                  (equal (a7-cv-indexes v1) (a7-cv-indexes v2))
                  (equal (a7-cv-commitments v1) (a7-cv-commitments v2))
                  (equal (dr-date-range-setup (a7-cv-attribute v1) (a7-pe-params pe1))
                         (dr-date-range-setup (a7-cv-attribute v2) (a7-pe-params pe2))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ev-f-steps
                 (:instance ev-verifier-statements-parts (iss iss1) (req req1) (parsed parsed1))
                 (:instance ev-verifier-statements-parts (iss iss2) (req req2) (parsed parsed2))
                 (:instance ev-nth-verifier-views (pes (a7-req-plugins req1)) (issuers iss1)
                            (pcs (nth 0 parsed1)) (request req1))
                 (:instance ev-nth-verifier-views (pes (a7-req-plugins req2)) (issuers iss2)
                            (pcs (nth 0 parsed2)) (request req2))
                 (:instance ev-view-of-entry-binds (pe (nth p (a7-req-plugins req1)))
                            (is1 iss1) (is2 iss2) (pcs1 (nth 0 parsed1)) (pcs2 (nth 0 parsed2))
                            (r1 req1) (r2 req2))
                 (:instance ev-date-range-setup-of-essence
                            (attr (a7-cv-attribute
                                   (ev-view-of-entry (nth p (a7-req-plugins req1)) iss1
                                                     (nth 0 parsed1) req1)))
                            (params (a7-pe-params (nth p (a7-req-plugins req1)))))
                 (:instance ev-date-range-setup-of-essence
                            (attr (a7-cv-attribute
                                   (ev-view-of-entry (nth p (a7-req-plugins req1)) iss2
                                                     (nth 0 parsed2) req2)))
                            (params (a7-pe-params (nth p (a7-req-plugins req1))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ev-run-ok (:t len))))))

;; =============================================================================================
;; (g) through the range proof (A.7.3.5, RP-7 (a))
;; =============================================================================================

;; EV-2' (g): equal challenge inputs of the range proof (for bindings within range_challenge's
;; input conditions) give equal SHA256(env); that this means equal env is collision resistance
;; (assumption c) of A.9.3), not a hypothesis.
(defthm ev-2-range-env-digest
  (implies (and (rp-binding-ok inst b1 ds1 as1 bs1)
                (rp-binding-ok inst b2 ds2 as2 bs2)
                (equal (rp-challenge-input inst b1 ds1 as1 bs1)
                       (rp-challenge-input inst b2 ds2 as2 bs2)))
           (equal (a7-sha256 (a7-ec-env (rp-binding-env-context b1)))
                  (a7-sha256 (a7-ec-env (rp-binding-env-context b2)))))
  :rule-classes nil
  :hints (("Goal" :use rp-7-transcript-injective
           :in-theory (disable rp-7-transcript-injective rp-binding-ok rp-challenge-input
                               a7-sha256))))

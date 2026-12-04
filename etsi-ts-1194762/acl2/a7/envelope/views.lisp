; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; EV-3': disclosure states and plugin views, Annex A clauses A.7.1.6, A.7.1.11 and A.7.1.12,
; on the model of acl2/a7/envelope/.
;
; In words: "An attribute's messages are committed exactly when a plugin entry names it,
; disclosed exactly when the request discloses it, and hidden otherwise; the BBS proof and the
; plugin see the same commitments at the same message indexes."
;
; Statement: for a request with validate_request VALID (which checks that the schemas are
; valid, ev-valid-schemas-of-validate-request):
;  (a) for every credential k and message index j < L_k, with a the attribute whose index range
;      contains j (ev-attribute-at): the state disclosure_states(request, k, schema)[j] is
;      COMMIT exactly when a plugin entry names (k, a), DISCLOSE exactly when disclose_k names
;      a, and HIDE otherwise; the first two never hold together          ev-3-disclosure-state;
;  (b) message_indexes(request, k, schema) = (c_idx, d_idx) are exactly what A.6.1.4's
;      disclosure_indexes returns for those states, (d_idx, c_idx), so ProofVerify in
;      verify_presentation and verifier_statements use one commitment-to-index mapping
;      (A.7.1.12, last paragraph); both are valid index vectors
;                                   ev-3-indexes-are-disclosure-indexes, ev-3-indexes-valid;
;  (c) the view of entry p that verifier_statements computes is (k, attr, idx,
;      (commitments_k[position(c_idx, j)] for j in idx)) with (pos, attr, idx) =
;      find_attribute(schema_k, attribute), every j in idx has state COMMIT, and for a date
;      attribute idx has one index                                         ev-3-plugin-view;
;  (d) on the prover side, for a slot from prepare_credential and committed_input(slot,
;      credential, k, attribute): view(input) is (k, attr, idx, (slot.commitments[
;      position(slot.indexes, j)] for j in idx)), and with slot.indexes = c_idx (the check of
;      holder_statements, A.7.1.11) it is the verifier's view computed from the slot's
;      commitments                          ev-3-honest-view, ev-3-honest-view-is-verifier-view.
; Hypotheses: validate_request VALID where stated; (b) needs only the validity of the schema
; (valid_schema, kept: (b) has no validate_request). (c)'s conjunct "verifier_views succeeds"
; holds trivially (verifier_statements has no INVALID path for the views); it is kept.
; Assumptions: none.
; Statement helpers: ev-attribute-at (the attribute whose index range contains j),
; ev-entry-names-p (a plugin entry names (k, name)), ev-at-positions (the commitments at the
; positions of idx in c_idx), ev-all-commit-p (every index of idx has state COMMIT).

(in-package "ETSI-CD")

(include-book "binding")
(include-book "prover")
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/sets" :dir :system))

;; =============================================================================================
;; Statement helpers
;; =============================================================================================

;; Some plugin entry of PES names credential K and attribute NAME.
(defun ev-entry-names-p (pes k name)
  (if (endp pes)
      nil
    (or (and (equal (a7-pe-credential (car pes)) k)
             (equal (a7-pe-attribute (car pes)) name))
        (ev-entry-names-p (cdr pes) k name))))

;; The attribute whose index range (A.7.1.4 find_attribute's idx) contains the message index J:
;; the attributes in schema order, each covering message_count(attr) indexes from offset O.
(defun ev-attr-at-loop (attrs j o)
  (if (endp attrs)
      :none
    (let ((n (a7-message-count (car attrs))))
      (if (< j (+ o n))
          (car attrs)
        (ev-attr-at-loop (cdr attrs) j (+ o n))))))

(defun ev-attribute-at (schema j)
  (ev-attr-at-loop (a7-schema-attributes schema) j 0))

;; (commitments[position(c_idx, j)] for j in idx) (A.2.2 position).
(defun ev-at-positions (idx c-idx commitments)
  (if (endp idx)
      nil
    (cons (nth (cd7-position c-idx (car idx)) commitments)
          (ev-at-positions (cdr idx) c-idx commitments))))

;; Every message index of IDX has state COMMIT in STATES.
(defun ev-all-commit-p (idx states)
  (if (endp idx)
      t
    (and (equal (nth (car idx) states) :commit)
         (ev-all-commit-p (cdr idx) states))))

;; The tuples' accessors stay closed in this book; the rules below open them on explicit tuples.
(local (in-theory (disable a7-schema-id a7-schema-attributes a7-attr-name a7-attr-kind
                           a7-attr-type-id a7-attr-count a7-attr-bits a7-attr-blind
                           a7-ip-schema a7-ip-pk a7-found-pos a7-found-attr a7-found-idx
                           a7-req-audience a7-req-nonce a7-req-credentials a7-req-plugins
                           a7-creq-issuer-pk a7-creq-schema-digest a7-creq-disclose
                           a7-pe-plugin-id a7-pe-credential a7-pe-attribute a7-pe-params
                           a7-pc-disclosed a7-pc-bbs-proof a7-pc-commitments
                           a7-slot-issuer-params a7-slot-names a7-slot-indexes
                           a7-slot-commitments a7-slot-commitment-rands
                           a7-cred-issuer-params a7-cred-signature a7-cred-messages
                           a7-ci-credential a7-ci-attribute a7-ci-messages
                           a7-cm-index a7-cm-value a7-cm-opening a7-cm-commitment
                           a7-cv-credential a7-cv-attribute a7-cv-indexes a7-cv-commitments)))

(defthm ev-accessors-of-lists
  (and (equal (a7-found-pos (list a b c)) a)
       (equal (a7-found-attr (list a b c)) b)
       (equal (a7-found-idx (list a b c)) c)
       (equal (a7-cv-credential (list a b c d)) a)
       (equal (a7-cv-attribute (list a b c d)) b)
       (equal (a7-cv-indexes (list a b c d)) c)
       (equal (a7-cv-commitments (list a b c d)) d)
       (equal (a7-ci-credential (list a b c)) a)
       (equal (a7-ci-attribute (list a b c)) b)
       (equal (a7-ci-messages (list a b c)) c)
       (equal (a7-cm-index (list a b c d)) a)
       (equal (a7-cm-commitment (list a b c d)) d)
       (equal (a7-slot-issuer-params (list a b c d e)) a)
       (equal (a7-slot-names (list a b c d e)) b)
       (equal (a7-slot-indexes (list a b c d e)) c)
       (equal (a7-slot-commitments (list a b c d e)) d)
       (equal (a7-slot-commitment-rands (list a b c d e)) e))
  :hints (("Goal" :in-theory (enable a7-found-pos a7-found-attr a7-found-idx
                                     a7-cv-credential a7-cv-attribute a7-cv-indexes
                                     a7-cv-commitments a7-ci-credential a7-ci-attribute
                                     a7-ci-messages a7-cm-index a7-cm-commitment
                                     a7-slot-issuer-params a7-slot-names a7-slot-indexes
                                     a7-slot-commitments a7-slot-commitment-rands))))

(defthm ev-found-accessors-of-none
  (and (equal (a7-found-attr :none) nil)
       (equal (a7-found-idx :none) nil))
  :hints (("Goal" :in-theory (enable a7-found-attr a7-found-idx))))

;; =============================================================================================
;; The layout of a valid schema
;; =============================================================================================

(defun ev-attr-names (attrs)
  (if (endp attrs)
      nil
    (cons (a7-attr-name (car attrs)) (ev-attr-names (cdr attrs)))))

(defun ev-total (attrs)
  (if (endp attrs)
      0
    (+ (a7-message-count (car attrs)) (ev-total (cdr attrs)))))

(defun ev-counts-pos (attrs)
  (if (endp attrs)
      t
    (and (posp (a7-message-count (car attrs)))
         (ev-counts-pos (cdr attrs)))))

(defthm ev-total-natp
  (implies (ev-counts-pos attrs)
           (and (integerp (ev-total attrs))
                (<= 0 (ev-total attrs))))
  :rule-classes ((:rewrite) (:linear :corollary (implies (ev-counts-pos attrs)
                                                        (<= 0 (ev-total attrs))))))

(local
 (defthm ev-counts-pos-of-valid-schema-loop
   (implies (a7-valid-schema-loop attrs prev l)
            (ev-counts-pos attrs))))

(local
 (defthm ev-len-of-repeat-scalar
   (equal (len (a7-repeat-scalar n)) (nfix n))))

(defthm ev-len-message-types-loop
  (implies (ev-counts-pos attrs)
           (equal (len (a7-schema-message-types-loop attrs)) (ev-total attrs))))

(defthm ev-valid-schema-layout
  (implies (a7-valid-schema schema)
           (and (ev-counts-pos (a7-schema-attributes schema))
                (true-listp (a7-schema-attributes schema))
                (equal (len (a7-schema-message-types schema))
                       (ev-total (a7-schema-attributes schema)))))
  :hints (("Goal" :in-theory (enable a7-schema-message-types))))

(defthm ev-total-of-valid
  (implies (a7-valid-schema schema)
           (<= (ev-total (a7-schema-attributes schema)) 128))
  :rule-classes :linear
  :hints (("Goal" :use (ev-len-message-types-of-valid ev-valid-schema-layout)
           :in-theory (disable ev-len-message-types-of-valid ev-valid-schema-layout
                               a7-valid-schema))))

;; find_attribute on the schema returns, for the attribute at position a with offset o (the
;; message count of the attributes before it), (a, attr, (o, ..., o + n - 1)).
(defun ev-find-consistent (attrs schema a o)
  (if (endp attrs)
      t
    (and (equal (a7-find-attribute schema (a7-attr-name (car attrs)))
                (list a (car attrs) (a7-index-range o (a7-message-count (car attrs)))))
         (ev-find-consistent (cdr attrs) schema (+ 1 a) (+ o (a7-message-count (car attrs)))))))

(defthm ev-find-consistent-car
  (implies (and (ev-find-consistent attrs schema a o)
                (consp attrs))
           (equal (a7-find-attribute schema (a7-attr-name (car attrs)))
                  (list a (car attrs) (a7-index-range o (a7-message-count (car attrs)))))))

(local
 (defthm ev-not-member-name-of-valid-schema-loop
   (implies (and (a7-valid-schema-loop attrs prev l)
                 (member-equal x prev))
            (not (member-equal x (ev-attr-names attrs))))))

(local
 (defthm ev-no-duplicate-names-of-valid-schema-loop
   (implies (a7-valid-schema-loop attrs prev l)
            (no-duplicatesp-equal (ev-attr-names attrs)))
   :hints (("Goal" :induct (a7-valid-schema-loop attrs prev l))
           ("Subgoal *1/5" :use (:instance ev-not-member-name-of-valid-schema-loop
                                           (attrs (cdr attrs))
                                           (prev (append prev (list (a7-attr-name (car attrs)))))
                                           (l (+ l (a7-message-count (car attrs))))
                                           (x (a7-attr-name (car attrs)))))
           ("Subgoal *1/3" :use (:instance ev-not-member-name-of-valid-schema-loop
                                           (attrs (cdr attrs))
                                           (prev (append prev (list (a7-attr-name (car attrs)))))
                                           (l (+ l (a7-message-count (car attrs))))
                                           (x (a7-attr-name (car attrs))))))))

(local
 (defthm ev-attr-names-of-append
   (equal (ev-attr-names (append a b))
          (append (ev-attr-names a) (ev-attr-names b)))))

(local
 (defthm ev-total-of-append
   (equal (ev-total (append a b))
          (+ (ev-total a) (ev-total b)))))

(local
 (defthm ev-no-dup-append-facts
   (implies (no-duplicatesp-equal (append x y))
            (and (no-duplicatesp-equal y)
                 (implies (member-equal e y) (not (member-equal e x)))))))

(defun ev-ao-ind (attrs a o)
  (if (endp attrs)
      (list a o)
    (ev-ao-ind (cdr attrs) (+ 1 a) (+ o (a7-message-count (car attrs))))))

(local
 (defthm ev-find-loop-append
   (implies (and (not (member-equal name (ev-attr-names pre)))
                 (acl2-numberp a) (acl2-numberp o))
            (equal (a7-find-attribute-loop (append pre post) name a o)
                   (a7-find-attribute-loop post name (+ a (len pre)) (+ o (ev-total pre)))))
   :hints (("Goal" :induct (ev-ao-ind pre a o)))))

(local
 (defun ev-fc-ind (pre post)
   (if (endp post)
       (list pre post)
     (ev-fc-ind (append pre (list (car post))) (cdr post)))))

(local
 (defthm ev-find-consistent-suffix
   (implies (and (equal (a7-schema-attributes schema) (append pre post))
                 (no-duplicatesp-equal (ev-attr-names (append pre post))))
            (ev-find-consistent post schema (len pre) (ev-total pre)))
   :hints (("Goal" :induct (ev-fc-ind pre post)
            :in-theory (enable a7-find-attribute))
           ("Subgoal *1/2" :use ((:instance ev-find-loop-append (name (a7-attr-name (car post)))
                                            (a 0) (o 0))
                                 (:instance ev-no-dup-append-facts
                                            (x (ev-attr-names pre))
                                            (y (ev-attr-names post))
                                            (e (a7-attr-name (car post)))))))))

(defthm ev-find-consistent-of-valid
  (implies (a7-valid-schema schema)
           (ev-find-consistent (a7-schema-attributes schema) schema 0 0))
  :hints (("Goal" :use (:instance ev-find-consistent-suffix (pre nil)
                                  (post (a7-schema-attributes schema)))
           :in-theory (disable ev-find-consistent-suffix))))

;; =============================================================================================
;; message_indexes in offset form
;; =============================================================================================

;; The indexes of the committed attributes, and of the disclosed attributes that are not
;; committed, attributes in schema order from offset O.
(defun ev-c-part (attrs o committed)
  (if (endp attrs)
      nil
    (let ((n (a7-message-count (car attrs))))
      (append (if (member-equal (a7-attr-name (car attrs)) committed) (a7-index-range o n) nil)
              (ev-c-part (cdr attrs) (+ o n) committed)))))

(defun ev-d-part (attrs o committed disclose)
  (if (endp attrs)
      nil
    (let ((n (a7-message-count (car attrs)))
          (name (a7-attr-name (car attrs))))
      (append (if (and (not (member-equal name committed)) (member-equal name disclose))
                  (a7-index-range o n)
                nil)
              (ev-d-part (cdr attrs) (+ o n) committed disclose)))))

(local
 (defun ev-mi-ind (attrs a o c d committed disclose)
   (if (endp attrs)
       (list a o c d)
     (let* ((n (a7-message-count (car attrs)))
            (name (a7-attr-name (car attrs)))
            (idx (a7-index-range o n)))
       (cond ((member-equal name committed)
              (ev-mi-ind (cdr attrs) (+ 1 a) (+ o n) (append c idx) d committed disclose))
             ((member-equal name disclose)
              (ev-mi-ind (cdr attrs) (+ 1 a) (+ o n) c (append d idx) committed disclose))
             (t (ev-mi-ind (cdr attrs) (+ 1 a) (+ o n) c d committed disclose)))))))

(local
 (defthm ev-true-listp-index-range-0
   (true-listp (a7-index-range o n))))

(local
 (defthm ev-message-indexes-loop-offset-form
   (implies (and (ev-find-consistent attrs schema a o)
                 (true-listp c) (true-listp d))
            (equal (a7-message-indexes-loop attrs schema committed disclose c d)
                   (list (append c (ev-c-part attrs o committed))
                         (append d (ev-d-part attrs o committed disclose)))))
   :hints (("Goal" :induct (ev-mi-ind attrs a o c d committed disclose)
            :in-theory (disable a7-find-attribute)))))

(defthm ev-message-indexes-offset-form
  (implies (a7-valid-schema schema)
           (equal (a7-message-indexes request k schema)
                  (list (ev-c-part (a7-schema-attributes schema) 0
                                   (a7-committed-attributes request k schema))
                        (ev-d-part (a7-schema-attributes schema) 0
                                   (a7-committed-attributes request k schema)
                                   (a7-creq-disclose (nth k (a7-req-credentials request)))))))
  :hints (("Goal" :use (ev-find-consistent-of-valid
                        (:instance ev-message-indexes-loop-offset-form
                                   (attrs (a7-schema-attributes schema)) (a 0) (o 0)
                                   (committed (a7-committed-attributes request k schema))
                                   (disclose (a7-creq-disclose
                                              (nth k (a7-req-credentials request))))
                                   (c nil) (d nil)))
           :in-theory (disable a7-valid-schema a7-committed-attributes
                               ev-find-consistent-of-valid ev-message-indexes-loop-offset-form))))

;; =============================================================================================
;; Membership
;; =============================================================================================

(defthm ev-member-index-range
  (implies (natp o)
           (iff (member-equal j (a7-index-range o n))
                (and (integerp j) (<= o j) (< j (+ o (nfix n)))))))

(defthm ev-member-index-range-facts
  (implies (and (member-equal j (a7-index-range o n))
                (integerp o))
           (and (integerp j) (<= o j) (< j (+ o (nfix n)))))
  :rule-classes
  ((:forward-chaining :corollary (implies (and (member-equal j (a7-index-range o n))
                                               (integerp o))
                                          (and (integerp j) (<= o j))))))

(defthm ev-member-c-part
  (implies (and (natp o) (integerp j) (ev-counts-pos attrs))
           (iff (member-equal j (ev-c-part attrs o committed))
                (and (<= o j)
                     (< j (+ o (ev-total attrs)))
                     (member-equal (a7-attr-name (ev-attr-at-loop attrs j o)) committed)))))

(defthm ev-member-d-part
  (implies (and (natp o) (integerp j) (ev-counts-pos attrs))
           (iff (member-equal j (ev-d-part attrs o committed disclose))
                (and (<= o j)
                     (< j (+ o (ev-total attrs)))
                     (not (member-equal (a7-attr-name (ev-attr-at-loop attrs j o)) committed))
                     (member-equal (a7-attr-name (ev-attr-at-loop attrs j o)) disclose)))))

;; The attribute at index j is an attribute of the schema whose idx contains j.
(defthm ev-attr-at-facts
  (implies (and (ev-find-consistent attrs schema a o)
                (natp o) (integerp j) (ev-counts-pos attrs)
                (<= o j) (< j (+ o (ev-total attrs))))
           (and (member-equal (ev-attr-at-loop attrs j o) attrs)
                (member-equal j (a7-found-idx
                                 (a7-find-attribute
                                  schema (a7-attr-name (ev-attr-at-loop attrs j o)))))))
  :hints (("Goal" :induct (ev-ao-ind attrs a o) :in-theory (disable a7-find-attribute))))

;; The idx of an attribute of the schema lies in [o, o + total).
(defthm ev-found-idx-bounds
  (implies (and (ev-find-consistent attrs schema a o)
                (natp o) (ev-counts-pos attrs)
                (member-equal x attrs)
                (member-equal j (a7-found-idx (a7-find-attribute schema (a7-attr-name x)))))
           (and (integerp j)
                (<= o j)
                (< j (+ o (ev-total attrs)))))
  :rule-classes nil
  :hints (("Goal" :induct (ev-ao-ind attrs a o) :in-theory (disable a7-find-attribute))))

;; Conversely, the attribute at an index of the idx of x is x.
(defthm ev-attr-at-of-found-idx
  (implies (and (ev-find-consistent attrs schema a o)
                (natp o) (ev-counts-pos attrs)
                (member-equal x attrs)
                (member-equal j (a7-found-idx (a7-find-attribute schema (a7-attr-name x)))))
           (equal (ev-attr-at-loop attrs j o) x))
  :hints (("Goal" :induct (ev-ao-ind attrs a o) :in-theory (disable a7-find-attribute))
          ("Subgoal *1/2" :use (:instance ev-found-idx-bounds
                                          (attrs (cdr attrs)) (a (+ 1 a))
                                          (o (+ o (a7-message-count (car attrs))))))))

(local
 (defthm ev-member-names-when-member
   (implies (member-equal x attrs)
            (member-equal (a7-attr-name x) (ev-attr-names attrs)))))

;; committed_attributes: the names of the schema's attributes that some plugin entry names for
;; credential k.
(local
 (defthm ev-member-committed-inner
   (iff (member-equal y (a7-committed-attributes-inner pes k name names))
        (or (member-equal y names)
            (and (equal y name) (ev-entry-names-p pes k name))))))

(local
 (defthm ev-member-committed-loop
   (iff (member-equal y (a7-committed-attributes-loop attrs pes k names))
        (or (member-equal y names)
            (and (member-equal y (ev-attr-names attrs))
                 (ev-entry-names-p pes k y))))))

(defthm ev-member-committed-attributes
  (iff (member-equal y (a7-committed-attributes request k schema))
       (and (member-equal y (ev-attr-names (a7-schema-attributes schema)))
            (ev-entry-names-p (a7-req-plugins request) k y))))

;; =============================================================================================
;; disclosure_states
;; =============================================================================================

(local
 (defthm ev-nth-states-loop
   (implies (and (natp x) (natp l) (integerp j) (<= x j) (< j l))
            (equal (nth (- j x) (a7-states-loop x l c d))
                   (cond ((member-equal j c) :commit)
                         ((member-equal j d) :disclose)
                         (t :hide))))
   :hints (("Goal" :induct (a7-states-loop x l c d)))))

(local
 (defthm ev-len-states-loop
   (implies (and (natp x) (natp l))
            (equal (len (a7-states-loop x l c d)) (nfix (- l x))))))

(defthm ev-nth-disclosure-states
  (implies (and (a7-valid-schema schema)
                (natp j)
                (< j (len (a7-schema-message-types schema))))
           (equal (nth j (a7-disclosure-states request k schema))
                  (let ((idx (a7-message-indexes request k schema)))
                    (cond ((member-equal j (nth 0 idx)) :commit)
                          ((member-equal j (nth 1 idx)) :disclose)
                          (t :hide)))))
  :hints (("Goal" :use (:instance ev-nth-states-loop (x 0)
                                  (l (len (a7-schema-message-types schema)))
                                  (c (nth 0 (a7-message-indexes request k schema)))
                                  (d (nth 1 (a7-message-indexes request k schema))))
           :in-theory (disable ev-nth-states-loop a7-message-indexes a7-valid-schema
                               ev-message-indexes-offset-form))))

;; =============================================================================================
;; validate_request: committed attributes are Scalars, disclosed ones Octets
;; =============================================================================================

(defthm ev-plugins-ok-names
  (implies (and (a7-plugins-ok pes prev issuers)
                (ev-entry-names-p pes k name))
           (and (< k (len issuers))
                (not (equal (a7-find-attribute (a7-ip-schema (nth k issuers)) name) :none))
                (equal (a7-attr-kind (a7-found-attr (a7-find-attribute
                                                     (a7-ip-schema (nth k issuers)) name)))
                       :scalars)))
  :hints (("Goal" :in-theory (disable a7-find-attribute))))

(defthm ev-disclose-ok-member
  (implies (and (a7-disclose-ok d schema last)
                (member-equal name d))
           (and (not (equal (a7-find-attribute schema name) :none))
                (equal (a7-attr-kind (a7-found-attr (a7-find-attribute schema name)))
                       :octets)))
  :hints (("Goal" :in-theory (disable a7-find-attribute))))

(local
 (defun ev-cok-ind (k creqs issuers)
   (if (or (zp k) (endp creqs))
       (list k creqs issuers)
     (ev-cok-ind (- k 1) (cdr creqs) (cdr issuers)))))

(defthm ev-credentials-ok-nth
  (implies (and (a7-credentials-ok creqs issuers)
                (natp k)
                (< k (len creqs)))
           (a7-disclose-ok (a7-creq-disclose (nth k creqs))
                           (a7-ip-schema (nth k issuers)) -1))
  :hints (("Goal" :induct (ev-cok-ind k creqs issuers)
           :in-theory (e/d (nth) (a7-disclose-ok a7-schema-digest)))))

(defthm ev-validate-facts
  (implies (equal (a7-validate-request request issuers) :valid)
           (and (a7-plugins-ok (a7-req-plugins request) nil issuers)
                (a7-credentials-ok (a7-req-credentials request) issuers)
                (equal (len (a7-req-credentials request)) (len issuers))
                (consp issuers)))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable a7-plugins-ok a7-credentials-ok))))

(defthm ev-valid-schemas-nth
  (implies (and (a7-valid-schemas issuers) (natp k) (< k (len issuers)))
           (a7-valid-schema (a7-ip-schema (nth k issuers))))
  :hints (("Goal" :in-theory (e/d (nth) (a7-valid-schema)))))

;; =============================================================================================
;; (a)
;; =============================================================================================

(local
 (defthm ev-3-disclosure-state-of-valid
   (let* ((schema (a7-ip-schema (nth k issuers)))
          (name (a7-attr-name (ev-attribute-at schema j)))
          (commit (ev-entry-names-p (a7-req-plugins request) k name))
          (disclose (member-equal name (a7-creq-disclose (nth k (a7-req-credentials request))))))
     (implies (and (equal (a7-validate-request request issuers) :valid)
                   (a7-valid-schemas issuers)
                   (natp k)
                   (< k (len issuers))
                   (natp j)
                   (< j (len (a7-schema-message-types schema))))
              (and (member-equal j (a7-found-idx (a7-find-attribute schema name)))
                   (equal (nth j (a7-disclosure-states request k schema))
                          (cond (commit :commit)
                                (disclose :disclose)
                                (t :hide)))
                   (not (and commit disclose)))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-validate-facts
                  (:instance ev-attr-at-facts (attrs (a7-schema-attributes
                                                      (a7-ip-schema (nth k issuers))))
                             (schema (a7-ip-schema (nth k issuers))) (a 0) (o 0))
                  (:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil)
                             (name (a7-attr-name (ev-attribute-at (a7-ip-schema (nth k issuers))
                                                                  j))))
                  (:instance ev-disclose-ok-member
                             (d (a7-creq-disclose (nth k (a7-req-credentials request))))
                             (schema (a7-ip-schema (nth k issuers))) (last -1)
                             (name (a7-attr-name (ev-attribute-at (a7-ip-schema (nth k issuers))
                                                                  j)))))
            :in-theory (disable a7-validate-request a7-valid-schema a7-find-attribute
                                a7-disclosure-states a7-committed-attributes
                                ev-attr-at-facts ev-plugins-ok-names ev-disclose-ok-member
                                a7-plugins-ok a7-credentials-ok a7-disclose-ok)))))

;; EV-3' (a), without the hypothesis "every schema valid" (validate_request checks it).
(defthm ev-3-disclosure-state
  (let* ((schema (a7-ip-schema (nth k issuers)))
         (name (a7-attr-name (ev-attribute-at schema j)))
         (commit (ev-entry-names-p (a7-req-plugins request) k name))
         (disclose (member-equal name (a7-creq-disclose (nth k (a7-req-credentials request))))))
    (implies (and (equal (a7-validate-request request issuers) :valid)
                  (natp k)
                  (< k (len issuers))
                  (natp j)
                  (< j (len (a7-schema-message-types schema))))
             (and (member-equal j (a7-found-idx (a7-find-attribute schema name)))
                  (equal (nth j (a7-disclosure-states request k schema))
                         (cond (commit :commit)
                               (disclose :disclose)
                               (t :hide)))
                  (not (and commit disclose)))))
  :rule-classes nil
  :hints (("Goal" :use (ev-3-disclosure-state-of-valid ev-valid-schemas-of-validate-request)
           :in-theory (theory 'minimal-theory))))

;; =============================================================================================
;; (b)
;; =============================================================================================

;; The indexes in [x, l) that are in C, and those not in C but in D, in increasing order.
(defun ev-filt-c (x l c)
  (declare (xargs :measure (nfix (- (nfix l) (nfix x)))))
  (if (or (not (natp x)) (not (natp l)) (>= x l))
      nil
    (if (member-equal x c)
        (cons x (ev-filt-c (+ 1 x) l c))
      (ev-filt-c (+ 1 x) l c))))

(defun ev-filt-d (x l c d)
  (declare (xargs :measure (nfix (- (nfix l) (nfix x)))))
  (if (or (not (natp x)) (not (natp l)) (>= x l))
      nil
    (if (and (not (member-equal x c)) (member-equal x d))
        (cons x (ev-filt-d (+ 1 x) l c d))
      (ev-filt-d (+ 1 x) l c d))))

(local
 (defthm ev-disclosure-indexes-loop-of-states
   (equal (mm-disclosure-indexes-loop (a7-states-loop x l c d) x)
          (list (ev-filt-d x l c d) (ev-filt-c x l c)))
   :hints (("Goal" :induct (a7-states-loop x l c d)))))

;; A strictly increasing vector of integers in [lo, hi).
(defun ev-incr (c lo hi)
  (if (atom c)
      (null c)
    (and (integerp (car c))
         (<= lo (car c))
         (< (car c) hi)
         (ev-incr (cdr c) (+ 1 (car c)) hi))))

(local
 (defthm ev-true-listp-when-incr
   (implies (ev-incr c lo hi) (true-listp c))
   :rule-classes :forward-chaining))

(local
 (defthm ev-incr-member-bound
   (implies (and (ev-incr c lo hi) (member-equal tt c))
            (and (<= lo tt) (< tt hi) (integerp tt)))
   :rule-classes nil))

(local
 (defthm ev-incr-weaken
   (implies (and (ev-incr c lo hi) (<= lo2 lo) (<= hi hi2))
            (ev-incr c lo2 hi2))))

(local
 (defthm ev-incr-append
   (implies (and (ev-incr a lo m) (ev-incr b m hi) (<= lo m) (<= m hi) (integerp m))
            (ev-incr (append a b) lo hi))
   :hints (("Goal" :induct (ev-incr a lo m)))))

(local
 (defthm ev-incr-index-range
   (implies (and (integerp o) (natp n))
            (ev-incr (a7-index-range o n) o (+ o n)))))

(local
 (defthm ev-incr-append-range
   (implies (and (integerp o) (natp n)
                 (ev-incr rest (+ o n) hi)
                 (<= (+ o n) hi))
            (ev-incr (append (a7-index-range o n) rest) o hi))
   :hints (("Goal" :induct (a7-index-range o n)))))

(local
 (defthm ev-incr-c-part
   (implies (and (integerp o) (ev-counts-pos attrs))
            (ev-incr (ev-c-part attrs o committed) o (+ o (ev-total attrs))))
   :hints (("Goal" :in-theory (disable ev-incr-append)))))

(local
 (defthm ev-incr-d-part
   (implies (and (integerp o) (ev-counts-pos attrs))
            (ev-incr (ev-d-part attrs o committed disclose) o (+ o (ev-total attrs))))
   :hints (("Goal" :in-theory (disable ev-incr-append)))))

(local
 (defthm ev-incr-parts-0
   (implies (ev-counts-pos attrs)
            (and (ev-incr (ev-c-part attrs 0 committed) 0 (ev-total attrs))
                 (ev-incr (ev-d-part attrs 0 committed disclose) 0 (ev-total attrs))))
   :hints (("Goal" :use ((:instance ev-incr-c-part (o 0))
                         (:instance ev-incr-d-part (o 0)))
            :in-theory (disable ev-incr-c-part ev-incr-d-part)))))

(local
 (defthm ev-filt-c-of-cdr
   (implies (and (consp c) (integerp x) (< (car c) x))
            (equal (ev-filt-c x l c) (ev-filt-c x l (cdr c))))))

(local
 (defun ev-filt-ind (x l c)
   (declare (xargs :measure (nfix (- (nfix l) (nfix x)))))
   (if (or (not (natp x)) (not (natp l)) (>= x l))
       c
     (if (and (consp c) (equal (car c) x))
         (ev-filt-ind (+ 1 x) l (cdr c))
       (ev-filt-ind (+ 1 x) l c)))))

(local
 (defthm ev-filt-c-of-nil
   (equal (ev-filt-c x l nil) nil)))

(local
 (defthm ev-incr-not-member-below
   (implies (and (ev-incr c lo hi) (< x lo))
            (not (member-equal x c)))))

(local
 (defthm ev-incr-self
   (implies (and (ev-incr c lo hi) (consp c))
            (ev-incr c (car c) hi))))

(local
 (defthm ev-filt-c-of-incr
   (implies (and (ev-incr c x l) (natp x) (natp l))
            (equal (ev-filt-c x l c) c))
   :hints (("Goal" :induct (ev-filt-ind x l c))
           ("Subgoal *1/2" :use ((:instance ev-incr-self (lo x) (hi l))
                                 (:instance ev-incr-weaken (lo2 (+ 1 x)) (lo (car c))
                                            (hi l) (hi2 l))
                                 (:instance ev-incr-not-member-below (lo (car c)) (hi l))))
           ("Subgoal *1/1" :cases ((consp c))))))

;; No index is both in c_idx and in d_idx.
(defthm ev-c-part-d-part-disjoint
  (implies (and (integerp x)
                (ev-counts-pos attrs)
                (member-equal x (ev-c-part attrs 0 committed)))
           (not (member-equal x (ev-d-part attrs 0 committed disclose)))))

;; The first index of [x, l) in both C and D, or NIL.
(defun ev-first-common (x l c d)
  (declare (xargs :measure (nfix (- (nfix l) (nfix x)))))
  (if (or (not (natp x)) (not (natp l)) (>= x l))
      nil
    (if (and (member-equal x c) (member-equal x d))
        x
      (ev-first-common (+ 1 x) l c d))))

(local
 (defthm ev-first-common-facts
   (implies (ev-first-common x l c d)
            (and (integerp (ev-first-common x l c d))
                 (member-equal (ev-first-common x l c d) c)
                 (member-equal (ev-first-common x l c d) d)))))

(local
 (defthm ev-filt-d-when-no-common
   (implies (not (ev-first-common x l c d))
            (equal (ev-filt-d x l c d) (ev-filt-c x l d)))))

(local
 (defthm ev-filt-d-of-parts
   (implies (ev-counts-pos attrs)
            (equal (ev-filt-d x l (ev-c-part attrs 0 committed)
                              (ev-d-part attrs 0 committed disclose))
                   (ev-filt-c x l (ev-d-part attrs 0 committed disclose))))
   :hints (("Goal" :use ((:instance ev-filt-d-when-no-common
                                    (c (ev-c-part attrs 0 committed))
                                    (d (ev-d-part attrs 0 committed disclose)))
                         (:instance ev-first-common-facts
                                    (c (ev-c-part attrs 0 committed))
                                    (d (ev-d-part attrs 0 committed disclose)))
                         (:instance ev-c-part-d-part-disjoint
                                    (x (ev-first-common x l (ev-c-part attrs 0 committed)
                                                        (ev-d-part attrs 0 committed
                                                                   disclose)))))
            :in-theory (disable ev-filt-d-when-no-common ev-first-common-facts
                                ev-c-part-d-part-disjoint ev-member-c-part ev-member-d-part
                                ev-first-common ev-filt-d ev-filt-c ev-c-part ev-d-part)))))

;; EV-3' (b): message_indexes = (c_idx, d_idx) and disclosure_indexes(states, L) = (d_idx, c_idx).
(defthm ev-3-indexes-are-disclosure-indexes
  (implies (a7-valid-schema schema)
           (equal (mm-disclosure-indexes (a7-disclosure-states request k schema)
                                         (len (a7-schema-message-types schema)))
                  (list (nth 1 (a7-message-indexes request k schema))
                        (nth 0 (a7-message-indexes request k schema)))))
  :hints (("Goal" :in-theory (disable a7-valid-schema a7-committed-attributes))))

;; Both index vectors are valid (A.6.1.4 valid_indexes) for L.
(local
 (defthm ev-valid-indexes-loop-of-incr
   (implies (and (ev-incr c lo hi) (<= 0 lo))
            (mm-valid-indexes-loop c hi))))

(local
 (defthm ev-valid-indexes-member-bound
   (implies (and (mm-valid-indexes-loop c l) (member-equal tt c))
            (and (natp tt) (< tt l)))
   :rule-classes nil))

(defthm ev-3-indexes-valid
  (implies (a7-valid-schema schema)
           (let ((idx (a7-message-indexes request k schema))
                 (l (len (a7-schema-message-types schema))))
             (and (mm-valid-indexes-loop (nth 0 idx) l)
                  (mm-valid-indexes-loop (nth 1 idx) l)
                  (true-listp (nth 0 idx))
                  (true-listp (nth 1 idx)))))
  :hints (("Goal" :use ((:instance ev-valid-indexes-loop-of-incr
                                   (c (ev-c-part (a7-schema-attributes schema) 0
                                                 (a7-committed-attributes request k schema)))
                                   (lo 0) (hi (ev-total (a7-schema-attributes schema))))
                        (:instance ev-valid-indexes-loop-of-incr
                                   (c (ev-d-part (a7-schema-attributes schema) 0
                                                 (a7-committed-attributes request k schema)
                                                 (a7-creq-disclose
                                                  (nth k (a7-req-credentials request)))))
                                   (lo 0) (hi (ev-total (a7-schema-attributes schema))))
                        (:instance ev-incr-parts-0 (attrs (a7-schema-attributes schema))
                                   (committed (a7-committed-attributes request k schema))
                                   (disclose (a7-creq-disclose
                                              (nth k (a7-req-credentials request))))))
           :in-theory (disable a7-valid-schema a7-committed-attributes
                               ev-valid-indexes-loop-of-incr ev-incr-parts-0))))

;; =============================================================================================
;; (c) the verifier's view of an entry
;; =============================================================================================

(local
 (defthm ev-true-listp-found-idx-loop
   (true-listp (a7-found-idx (a7-find-attribute-loop attrs name a o)))
   :hints (("Goal" :in-theory (enable a7-found-idx)))))

(local
 (defthm ev-true-listp-found-idx
   (true-listp (a7-found-idx (a7-find-attribute schema name)))
   :hints (("Goal" :in-theory (enable a7-find-attribute)))))

(local
 (defthm ev-find-loop-facts
   (let ((found (a7-find-attribute-loop attrs name a o)))
     (implies (not (eq found :none))
              (and (equal (a7-attr-name (a7-found-attr found)) name)
                   (member-equal (a7-found-attr found) attrs))))
   :rule-classes nil))

(defthm ev-find-facts
  (let ((found (a7-find-attribute schema name)))
    (implies (not (equal found :none))
             (and (equal (a7-attr-name (a7-found-attr found)) name)
                  (member-equal (a7-found-attr found) (a7-schema-attributes schema)))))
  :hints (("Goal" :use (:instance ev-find-loop-facts (attrs (a7-schema-attributes schema))
                                  (a 0) (o 0)))))

(defthm ev-found-attr-name-when-kind
  (implies (equal (a7-attr-kind (a7-found-attr (a7-find-attribute schema name))) :scalars)
           (equal (a7-attr-name (a7-found-attr (a7-find-attribute schema name))) name))
  :hints (("Goal" :use ev-find-facts
           :cases ((equal (a7-find-attribute schema name) :none))
           :in-theory (disable ev-find-facts a7-find-attribute))))

(local
 (defthm ev-nth-of-nfix
   (equal (nth (nfix k) l) (nth k l))
   :hints (("Goal" :in-theory (enable nth)))))

(defthm ev-valid-schemas-nth-any
  (implies (and (a7-valid-schemas issuers) (consp issuers) (< k (len issuers)))
           (a7-valid-schema (a7-ip-schema (nth k issuers))))
  :hints (("Goal" :use (:instance ev-valid-schemas-nth (k (nfix k)))
           :in-theory (disable ev-valid-schemas-nth a7-valid-schema))))

;; An index of a committed attribute is in the c-part.
(local
 (defthm ev-idx-in-c-part
   (implies (and (a7-valid-schema schema)
                 (not (equal (a7-find-attribute schema name) :none))
                 (member-equal name committed)
                 (member-equal j (a7-found-idx (a7-find-attribute schema name))))
            (member-equal j (ev-c-part (a7-schema-attributes schema) 0 committed)))
   :hints (("Goal"
            :use (ev-find-facts
                  ev-find-consistent-of-valid
                  ev-valid-schema-layout
                  (:instance ev-found-idx-bounds (attrs (a7-schema-attributes schema)) (a 0) (o 0)
                             (x (a7-found-attr (a7-find-attribute schema name))))
                  (:instance ev-attr-at-of-found-idx (attrs (a7-schema-attributes schema))
                             (a 0) (o 0)
                             (x (a7-found-attr (a7-find-attribute schema name))))
                  (:instance ev-member-c-part (attrs (a7-schema-attributes schema)) (o 0)))
            :in-theory (disable ev-find-facts ev-find-consistent-of-valid ev-valid-schema-layout
                                ev-attr-at-of-found-idx ev-member-c-part a7-valid-schema
                                a7-find-attribute ev-c-part ev-attr-at-loop)))))

;; Every index of the attribute that a plugin entry names for credential k is in c_idx.
(local
 (defthm ev-entry-idx-in-c-idx
   (let* ((schema (a7-ip-schema (nth k issuers)))
          (found (a7-find-attribute schema name)))
     (implies (and (a7-plugins-ok (a7-req-plugins request) nil issuers)
                   (a7-valid-schema schema)
                   (ev-entry-names-p (a7-req-plugins request) k name)
                   (member-equal j (a7-found-idx found)))
              (member-equal j (nth 0 (a7-message-indexes request k schema)))))
   :hints (("Goal"
            :use ((:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil))
                  (:instance ev-find-facts (schema (a7-ip-schema (nth k issuers))))
                  (:instance ev-message-indexes-offset-form
                             (schema (a7-ip-schema (nth k issuers))))
                  (:instance ev-member-committed-attributes
                             (y name) (schema (a7-ip-schema (nth k issuers))))
                  (:instance ev-member-names-when-member
                             (x (a7-found-attr (a7-find-attribute (a7-ip-schema (nth k issuers))
                                                                  name)))
                             (attrs (a7-schema-attributes (a7-ip-schema (nth k issuers)))))
                  (:instance ev-idx-in-c-part
                             (schema (a7-ip-schema (nth k issuers)))
                             (committed (a7-committed-attributes
                                         request k (a7-ip-schema (nth k issuers))))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(car-cons cdr-cons nth (:e zp)
                                         (:t ev-entry-names-p)))))))

;; The first element of X not in Y (a witness for subsetp-equal).
(defun ev-bad-elt (x y)
  (cond ((endp x) nil)
        ((member-equal (car x) y) (ev-bad-elt (cdr x) y))
        (t (car x))))

(local
 (defthm ev-bad-elt-witness
   (implies (not (subsetp-equal x y))
            (and (member-equal (ev-bad-elt x y) x)
                 (not (member-equal (ev-bad-elt x y) y))))))

(defthm ev-entry-idx-subset-of-plugins-ok
  (let* ((schema (a7-ip-schema (nth k issuers)))
         (found (a7-find-attribute schema name)))
    (implies (and (a7-plugins-ok (a7-req-plugins request) nil issuers)
                  (a7-valid-schema schema)
                  (ev-entry-names-p (a7-req-plugins request) k name))
             (subsetp-equal (a7-found-idx found)
                            (nth 0 (a7-message-indexes request k schema)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-bad-elt-witness
                                   (x (a7-found-idx (a7-find-attribute
                                                     (a7-ip-schema (nth k issuers)) name)))
                                   (y (nth 0 (a7-message-indexes
                                              request k (a7-ip-schema (nth k issuers))))))
                        (:instance ev-entry-idx-in-c-idx
                                   (j (ev-bad-elt
                                       (a7-found-idx (a7-find-attribute
                                                      (a7-ip-schema (nth k issuers)) name))
                                       (nth 0 (a7-message-indexes
                                               request k (a7-ip-schema (nth k issuers))))))))
           :in-theory (disable ev-bad-elt-witness ev-entry-idx-in-c-idx a7-find-attribute
                               a7-message-indexes ev-message-indexes-offset-form
                               a7-validate-request))))

(defthm ev-entry-idx-subset
  (let* ((schema (a7-ip-schema (nth k issuers)))
         (found (a7-find-attribute schema name)))
    (implies (and (equal (a7-validate-request request issuers) :valid)
                  (a7-valid-schemas issuers)
                  (ev-entry-names-p (a7-req-plugins request) k name))
             (subsetp-equal (a7-found-idx found)
                            (nth 0 (a7-message-indexes request k schema)))))
  :hints (("Goal" :use (ev-validate-facts ev-valid-schemas-nth-any
                         (:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil))
                         ev-entry-idx-subset-of-plugins-ok)
           :in-theory (theory 'minimal-theory))))

(defthm ev-entry-names-of-member
  (implies (member-equal pe pes)
           (ev-entry-names-p pes (a7-pe-credential pe) (a7-pe-attribute pe))))

(defthm ev-view-commitments-when-subset
  (implies (subsetp-equal idx c-idx)
           (equal (a7-view-commitments idx c-idx commitments)
                  (ev-at-positions idx c-idx commitments))))

(local
 (defthm ev-at-positions-not-invalid
   (not (equal (ev-at-positions idx c-idx commitments) :invalid))))

(local
 (defthm ev-entry-view-ok
   (implies (and (equal (a7-validate-request request issuers) :valid)
                 (a7-valid-schemas issuers)
                 (member-equal pe (a7-req-plugins request)))
            (let* ((k (a7-pe-credential pe))
                   (schema (a7-ip-schema (nth k issuers)))
                   (found (a7-find-attribute schema (a7-pe-attribute pe))))
              (and (not (equal found :none))
                   (not (equal (a7-view-commitments
                                (a7-found-idx found)
                                (car (a7-message-indexes request k schema))
                                cms)
                               :invalid)))))
   :hints (("Goal" :use ((:instance ev-entry-idx-subset
                                    (k (a7-pe-credential pe))
                                    (name (a7-pe-attribute pe)))
                         ev-validate-facts
                         (:instance ev-plugins-ok-names
                                    (pes (a7-req-plugins request)) (prev nil)
                                    (k (a7-pe-credential pe))
                                    (name (a7-pe-attribute pe))))
            :in-theory (disable ev-entry-idx-subset ev-plugins-ok-names a7-validate-request
                                a7-find-attribute a7-message-indexes a7-plugins-ok
                                ev-message-indexes-offset-form a7-credentials-ok
                                a7-valid-schemas)))))

(local
 (defthm ev-views-not-invalid
   (implies (and (equal (a7-validate-request request issuers) :valid)
                 (a7-valid-schemas issuers)
                 (subsetp-equal pes (a7-req-plugins request)))
            (not (equal (a7-verifier-views pes issuers pcs request) :invalid)))
   :hints (("Goal" :induct (a7-verifier-views pes issuers pcs request)
            :in-theory (disable a7-validate-request a7-find-attribute a7-message-indexes
                                ev-message-indexes-offset-form a7-view-commitments
                                a7-valid-schemas)))))

;; Every index of the entry's attribute has state COMMIT.
(local
 (defthm ev-all-commit-of-subset
   (implies (and (a7-valid-schema schema)
                 (subsetp-equal sub (nth 0 (a7-message-indexes request k schema))))
            (ev-all-commit-p sub (a7-disclosure-states request k schema)))
   :hints (("Goal" :induct (len sub)
            :in-theory (disable a7-valid-schema a7-message-indexes
                                ev-message-indexes-offset-form a7-disclosure-states))
           ("Subgoal *1/1" :use ((:instance ev-3-indexes-valid)
                                 (:instance ev-valid-indexes-member-bound
                                            (c (nth 0 (a7-message-indexes request k schema)))
                                            (l (len (a7-schema-message-types schema)))
                                            (tt (car sub))))))))

(local
 (defthm ev-len-index-range
   (equal (len (a7-index-range o n)) (nfix n))))

;; The idx of the attribute found for name is (o, ..., o + message_count(attr) - 1).
(local
 (defthm ev-found-idx-is-range
   (implies (and (ev-find-consistent attrs schema a o)
                 (member-equal x attrs))
            (equal (len (a7-found-idx (a7-find-attribute schema (a7-attr-name x))))
                   (nfix (a7-message-count x))))
   :hints (("Goal" :in-theory (disable a7-find-attribute)))))

(defthm ev-member-nth
  (implies (and (natp p) (< p (len l)))
           (member-equal (nth p l) l))
  :hints (("Goal" :in-theory (enable nth))))

;; EV-3' (c): the view of entry p that verifier_statements computes.
(local
 (defthm ev-3-plugin-view-of-valid
   (let* ((pes (a7-req-plugins request))
          (pe (nth p pes))
          (k (a7-pe-credential pe))
          (schema (a7-ip-schema (nth k issuers)))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (idx (a7-found-idx found))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (views (a7-verifier-views pes issuers pcs request)))
     (implies (and (equal (a7-validate-request request issuers) :valid)
                   (a7-valid-schemas issuers)
                   (natp p)
                   (< p (len pes)))
              (and (not (equal views :invalid))
                   (not (equal found :none))
                   (equal (nth p views)
                          (list k (a7-found-attr found) idx
                                (ev-at-positions idx c-idx (a7-pc-commitments (nth k pcs)))))
                   (subsetp-equal idx c-idx)
                   (ev-all-commit-p idx (a7-disclosure-states request k schema))
                   (implies (not (equal (dr-date-attribute-bits (a7-found-attr found)) :invalid))
                            (equal (len idx) 1)))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-validate-facts
                  (:instance ev-member-nth (l (a7-req-plugins request)))
                  (:instance ev-valid-schemas-nth-any
                             (k (a7-pe-credential (nth p (a7-req-plugins request)))))
                  (:instance ev-views-not-invalid (pes (a7-req-plugins request)))
                  (:instance ev-nth-verifier-views (pes (a7-req-plugins request)))
                  (:instance ev-entry-names-of-member (pe (nth p (a7-req-plugins request)))
                             (pes (a7-req-plugins request)))
                  (:instance ev-entry-idx-subset
                             (k (a7-pe-credential (nth p (a7-req-plugins request))))
                             (name (a7-pe-attribute (nth p (a7-req-plugins request)))))
                  (:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil)
                             (k (a7-pe-credential (nth p (a7-req-plugins request))))
                             (name (a7-pe-attribute (nth p (a7-req-plugins request)))))
                  (:instance ev-all-commit-of-subset
                             (schema (a7-ip-schema
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           issuers)))
                             (k (a7-pe-credential (nth p (a7-req-plugins request))))
                             (sub (a7-found-idx
                                   (a7-find-attribute
                                    (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                          issuers))
                                    (a7-pe-attribute (nth p (a7-req-plugins request)))))))
                  (:instance ev-find-facts
                             (schema (a7-ip-schema
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           issuers)))
                             (name (a7-pe-attribute (nth p (a7-req-plugins request)))))
                  (:instance ev-find-consistent-of-valid
                             (schema (a7-ip-schema
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           issuers))))
                  (:instance ev-found-idx-is-range
                             (attrs (a7-schema-attributes
                                     (a7-ip-schema
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           issuers))))
                             (schema (a7-ip-schema
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           issuers)))
                             (a 0) (o 0)
                             (x (a7-found-attr
                                 (a7-find-attribute
                                  (a7-ip-schema
                                   (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                        issuers))
                                  (a7-pe-attribute (nth p (a7-req-plugins request))))))))
            :in-theory (e/d (ev-view-of-entry a7-message-count)
                            (a7-validate-request a7-valid-schema a7-find-attribute
                             a7-message-indexes ev-message-indexes-offset-form
                             a7-disclosure-states a7-verifier-views ev-views-not-invalid
                             ev-nth-verifier-views ev-entry-names-of-member
                             ev-entry-idx-subset ev-plugins-ok-names ev-all-commit-of-subset
                             ev-find-facts ev-find-consistent-of-valid ev-found-idx-is-range
                             ev-member-nth ev-valid-schemas-nth-any
                             a7-plugins-ok a7-credentials-ok))))))

;; EV-3' (c), without the hypothesis "every schema valid" (as (a)).
(defthm ev-3-plugin-view
  (let* ((pes (a7-req-plugins request))
         (pe (nth p pes))
         (k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (found (a7-find-attribute schema (a7-pe-attribute pe)))
         (idx (a7-found-idx found))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (views (a7-verifier-views pes issuers pcs request)))
    (implies (and (equal (a7-validate-request request issuers) :valid)
                  (natp p)
                  (< p (len pes)))
             (and (not (equal views :invalid))
                  (not (equal found :none))
                  (equal (nth p views)
                         (list k (a7-found-attr found) idx
                               (ev-at-positions idx c-idx (a7-pc-commitments (nth k pcs)))))
                  (subsetp-equal idx c-idx)
                  (ev-all-commit-p idx (a7-disclosure-states request k schema))
                  (implies (not (equal (dr-date-attribute-bits (a7-found-attr found)) :invalid))
                           (equal (len idx) 1)))))
  :rule-classes nil
  :hints (("Goal" :use (ev-3-plugin-view-of-valid ev-valid-schemas-of-validate-request)
           :in-theory (theory 'minimal-theory))))

;; =============================================================================================
;; (d) the prover's view (A.7.1.11)
;; =============================================================================================

;; Every name of NAMES has its idx in INDEXES.
(defun ev-names-idx-ok (names indexes schema)
  (if (endp names)
      t
    (and (subsetp-equal (a7-found-idx (a7-find-attribute schema (car names))) indexes)
         (ev-names-idx-ok (cdr names) indexes schema))))

(local
 (defthm ev-names-idx-ok-of-append-indexes
   (implies (ev-names-idx-ok names indexes schema)
            (ev-names-idx-ok names (append indexes more) schema))))

(local
 (defthm ev-names-idx-ok-of-append-names
   (equal (ev-names-idx-ok (append names more) indexes schema)
          (and (ev-names-idx-ok names indexes schema)
               (ev-names-idx-ok more indexes schema)))))

(local
 (defthm ev-names-idx-ok-member
   (implies (and (ev-names-idx-ok names indexes schema)
                 (member-equal name names))
            (subsetp-equal (a7-found-idx (a7-find-attribute schema name)) indexes))))

(local
 (defthm ev-prepare-loop-names-idx
   (let ((res (a7-prepare-loop attrs schema committed names indexes)))
     (implies (and (not (equal res :invalid))
                   (ev-names-idx-ok names indexes schema))
              (ev-names-idx-ok (nth 0 res) (nth 1 res) schema)))
   :hints (("Goal" :induct (a7-prepare-loop attrs schema committed names indexes)
            :in-theory (disable a7-find-attribute))
           ("Subgoal *1/2" :use (:instance ev-find-facts (name (a7-attr-name (car attrs))))))))

(local
 (defthm ev-true-listp-prepare-loop
   (let ((res (a7-prepare-loop attrs schema committed names indexes)))
     (implies (and (not (equal res :invalid)) (true-listp indexes))
              (true-listp (nth 1 res))))
   :hints (("Goal" :in-theory (disable a7-find-attribute)))))

(local
 (defthm ev-names-idx-ok-of-empty
   (implies (and (ev-names-idx-ok names idx schema)
                 (true-listp idx)
                 (equal (len idx) 0))
            (ev-names-idx-ok names nil schema))))

;; The slot of prepare_credential: its names have their idx in its indexes.
(local
 (defthm ev-prepare-credential-slot
   (let ((slot (a7-prepare-credential credential committed rng)))
     (implies (not (mm-failp slot))
              (and (equal (a7-slot-issuer-params slot) (a7-cred-issuer-params credential))
                   (ev-names-idx-ok (a7-slot-names slot) (a7-slot-indexes slot)
                                    (a7-ip-schema (a7-cred-issuer-params credential))))))
   :hints (("Goal" :use ((:instance ev-prepare-loop-names-idx
                                    (attrs (a7-schema-attributes
                                            (a7-ip-schema (a7-cred-issuer-params credential))))
                                    (schema (a7-ip-schema (a7-cred-issuer-params credential)))
                                    (names nil) (indexes nil))
                         (:instance ev-true-listp-prepare-loop
                                    (attrs (a7-schema-attributes
                                            (a7-ip-schema (a7-cred-issuer-params credential))))
                                    (schema (a7-ip-schema (a7-cred-issuer-params credential)))
                                    (names nil) (indexes nil)))
            :in-theory (disable ev-prepare-loop-names-idx ev-true-listp-prepare-loop
                                a7-prepare-loop mm-precompute-commitment a7-find-attribute)))))

(local
 (defthm ev-committed-messages-view
   (let ((msgs (a7-committed-messages idx cmsgs indexes commitments rands)))
     (implies (and (not (equal msgs :invalid)) (true-listp idx))
              (and (equal (a7-cm-indexes msgs) idx)
                   (equal (a7-cm-commitments msgs)
                          (ev-at-positions idx indexes commitments)))))))

(local
 (defthm ev-true-listp-index-range
   (true-listp (a7-index-range o n))))



;; EV-3' (d): the view of the prover's committed input.
(defthm ev-3-honest-view
  (let* ((slot (a7-prepare-credential credential committed rng))
         (schema (a7-ip-schema (a7-cred-issuer-params credential)))
         (found (a7-find-attribute schema attribute))
         (idx (a7-found-idx found))
         (input (a7-committed-input slot credential k attribute)))
    (implies (and (not (mm-failp slot))
                  (not (equal input :invalid)))
             (and (equal (a7-slot-issuer-params slot) (a7-cred-issuer-params credential))
                  (subsetp-equal idx (a7-slot-indexes slot))
                  (equal (a7-view input)
                         (list k (a7-found-attr found) idx
                               (ev-at-positions idx (a7-slot-indexes slot)
                                                (a7-slot-commitments slot)))))))
  :rule-classes nil
  :hints (("Goal" :use (ev-prepare-credential-slot
                        (:instance ev-names-idx-ok-member
                                   (names (a7-slot-names
                                           (a7-prepare-credential credential committed rng)))
                                   (indexes (a7-slot-indexes
                                             (a7-prepare-credential credential committed rng)))
                                   (schema (a7-ip-schema (a7-cred-issuer-params credential)))
                                   (name attribute)))
           :in-theory (disable a7-prepare-credential ev-prepare-credential-slot
                               ev-names-idx-ok-member a7-find-attribute
                               a7-committed-messages))))

;; With slot.indexes = c_idx (holder_statements' check), issuers[k] the credential's issuer
;; parameters and the parsed commitments of credential k the slot's (present's check that the
;; BBS proof carries them), the prover's view is the verifier's view of the entry.
(defthm ev-3-honest-view-is-verifier-view
  (let* ((slot (a7-prepare-credential credential committed rng))
         (input (a7-committed-input slot credential k attribute)))
    (implies (and (not (mm-failp slot))
                  (not (equal input :invalid))
                  (equal (a7-pe-credential pe) k)
                  (equal (a7-pe-attribute pe) attribute)
                  (equal (nth k issuers) (a7-cred-issuer-params credential))
                  (equal (a7-slot-indexes slot)
                         (nth 0 (a7-message-indexes request k
                                                    (a7-ip-schema (nth k issuers)))))
                  (equal (a7-pc-commitments (nth k pcs)) (a7-slot-commitments slot)))
             (equal (a7-view input) (ev-view-of-entry pe issuers pcs request))))
  :rule-classes nil
  :hints (("Goal" :use ev-3-honest-view
           :in-theory (disable a7-prepare-credential a7-committed-input a7-view
                               a7-find-attribute a7-message-indexes
                               ev-message-indexes-offset-form))))

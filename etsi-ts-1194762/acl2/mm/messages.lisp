; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The mixed-message map of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A): validation predicates and disclosure_indexes (A.6.1.4), select and
; complement (A.2.2), messages_to_scalars (A.6.1.2) and BBS-12's messages_to_scalars
; (BBS-12 §4.1.2; BBS-15's, equal to it, is in bbs15.lisp), with
;
;  MM-2 (binding):     mm-2-binding, mm-2-difference-is-collision
;  MM-3 (validation):  mm-3-noncanonical-scalar-rejected, mm-3-noncanonical-scalar-invalid,
;                      mm-3-never-reduces, mm-3-select-type-at-original-index,
;                      mm-3-subset-checked-at-original-index,
;                      mm-3-subset-scalars-are-selected-scalars
;  MM-1b (part):       mm-1b-all-octets-is-bbs12-map (a lemma of
;                      mm-1b-all-octets-is-bbs15-map, bbs15.lisp)
;  index utilities:    mm-disclosure-indexes-valid (two disjoint valid_indexes vectors),
;                      mm-complement-member, mm-complement-ascending
;
; Representation: see hash.lisp. A message is an octet string or an integer (the two are
; disjoint: no integer is a list). The message types OCTETS and SCALAR are the keywords
; :OCTETS and :SCALAR; the disclosure states DISCLOSE, COMMIT, HIDE are :DISCLOSE, :COMMIT,
; :HIDE. Any other value is an unknown type or state. A vector is a true list.

(in-package "ETSI-CD")

(include-book "hash")
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/len" :dir :system))

;; A.5.1, A.6.1.4: "the present profile requires 0 <= L <= 2^64 - 2".
(defconst *mm-max-l* (- (expt 2 64) 2))

;; INVALID or ABORT: the result of an operation that did not return a value.
(defun mm-failp (x)
  (or (eq x :invalid) (eq x :abort)))

;; ---------------------------------------------------------------------------------------------
;; Validation predicates (A.6.1.4)

;; A.6.1.4 canonical_scalar(x): x is an integer such that 0 <= x < r.
(defun mm-canonical-scalar (x)
  (and (integerp x) (<= 0 x) (< x *mm-r*)))

;; A.6.1.4 nonzero_scalar(x).
(defun mm-nonzero-scalar (x)
  (and (mm-canonical-scalar x) (not (equal x 0))))

;; A.6.1.4 valid_scalars(x): every element of x satisfies canonical_scalar.
(defun mm-valid-scalars (x)
  (if (endp x)
      t
    (and (mm-canonical-scalar (car x))
         (mm-valid-scalars (cdr x)))))

;; A.6.1.4 valid_message_vector(messages).
(defun mm-valid-message-vector (messages)
  (and (<= (len messages) *mm-max-l*)
       (mm-valid-scalars messages)))

;; A.5.3.2.1: a message type is OCTETS or SCALAR.
(defun mm-message-type-p (ty)
  (or (eq ty :octets) (eq ty :scalar)))

;; A.6.1.4 valid_message_types, "every element is OCTETS or SCALAR".
(defun mm-all-message-types-p (types)
  (if (endp types)
      t
    (and (mm-message-type-p (car types))
         (mm-all-message-types-p (cdr types)))))

;; A.6.1.4 valid_message_types(message_types).
(defun mm-valid-message-types (message-types)
  (and (<= (len message-types) *mm-max-l*)
       (mm-all-message-types-p message-types)))

;; A.2.2 disjoint(I, J).
(defun mm-disjoint (i j)
  (not (intersectp-equal i j)))

;; A.6.1.4 distinct(x).
(defun mm-distinct (x)
  (no-duplicatesp-equal x))

;; A.6.1.4 valid_indexes(I, L), its FOR loop: each I[a] is an integer in 0..L-1 and
;; I[a-1] < I[a].
(defun mm-valid-indexes-loop (i l)
  (if (endp i)
      t
    (and (integerp (car i))
         (<= 0 (car i))
         (< (car i) l)
         (or (endp (cdr i))
             (< (car i) (cadr i)))
         (mm-valid-indexes-loop (cdr i) l))))

;; A.6.1.4 valid_indexes(I, L).
(defun mm-valid-indexes (i l)
  (and (not (> l *mm-max-l*))
       (mm-valid-indexes-loop i l)))

;; ---------------------------------------------------------------------------------------------
;; Vector operations (A.2.2)

;; A.2.2 select(x, I) = (x[i_0], ..., x[i_(k-1)]); select(x, ()) = ().
(defun mm-select (x i)
  (if (endp i)
      nil
    (cons (nth (car i) x)
          (mm-select x (cdr i)))))

;; A.2.2 complement(I, L): the ascending vector of the integers in 0..L-1 not in I.
;; mm-complement-loop collects them from x up to L-1.
(defun mm-complement-loop (x l i)
  (declare (xargs :measure (nfix (- (nfix l) (nfix x)))))
  (if (or (not (natp x)) (not (natp l)) (>= x l))
      nil
    (if (member-equal x i)
        (mm-complement-loop (+ 1 x) l i)
      (cons x (mm-complement-loop (+ 1 x) l i)))))

(defun mm-complement (i l)
  (mm-complement-loop 0 l i))

;; A.2.2 X[a..b], the inclusive slice; empty when b < a.
(defun mm-slice (x a b)
  (if (< b a)
      nil
    (take (+ 1 (- b a)) (nthcdr a x))))

;; ---------------------------------------------------------------------------------------------
;; disclosure_indexes (A.6.1.4)

;; The FOR loop from position tt on: (list disclosed_indexes commitment_indexes), or INVALID
;; on an unknown state.
(defun mm-disclosure-indexes-loop (ds tt)
  (if (endp ds)
      (list nil nil)
    (let ((rest (mm-disclosure-indexes-loop (cdr ds) (+ 1 tt)))
          (state (car ds)))
      (cond ((eq rest :invalid) :invalid)
            ((eq state :disclose) (list (cons tt (car rest)) (cadr rest)))
            ((eq state :commit) (list (car rest) (cons tt (cadr rest))))
            ((eq state :hide) rest)
            (t :invalid)))))

;; A.6.1.4 disclosure_indexes(message_disclosures, L).
(defun mm-disclosure-indexes (message-disclosures l)
  (if (or (> l *mm-max-l*)
          (not (equal (len message-disclosures) l)))
      :invalid
    (mm-disclosure-indexes-loop message-disclosures 0)))

;; ---------------------------------------------------------------------------------------------
;; messages_to_scalars (A.6.1.2)

;; A.6.1.2: map_dst = api_id || "MAP_MSG_TO_SCALAR_AS_HASH_" (also BBS-12 and BBS-15 §4.1.2).
(defun mm-map-dst (api-id)
  (append api-id (mm-ascii "MAP_MSG_TO_SCALAR_AS_HASH_")))

;; The two accepting branches of the loop of A.6.1.2: message msg is accepted under type ty.
(defun mm-message-matches-type (msg ty)
  (or (and (eq ty :octets) (mm-octetsp msg))
      (and (eq ty :scalar) (mm-canonical-scalar msg))))

;; The scalar the loop of A.6.1.2 appends for an accepted message: hash_to_scalar(msg,
;; map_dst) for OCTETS (HM2S_), msg itself for SCALAR (S2S_, the identity).
(defun mm-map-message (msg ty map-dst)
  (if (eq ty :octets)
      (mm-hash-to-scalar msg map-dst)
    msg))

;; A.6.1.2, the FOR loop over t = 0, ..., L-1.
(defun mm-messages-to-scalars-loop (messages types map-dst)
  (if (endp messages)
      nil
    (let ((msg (car messages))
          (ty (car types)))
      (cond ((and (eq ty :octets) (mm-octetsp msg))
             (let ((s (mm-hash-to-scalar msg map-dst)))
               (if (eq s :abort)
                   :abort
                 (let ((rest (mm-messages-to-scalars-loop (cdr messages) (cdr types) map-dst)))
                   (if (mm-failp rest) rest (cons s rest))))))
            ((and (eq ty :scalar) (mm-canonical-scalar msg))
             (let ((rest (mm-messages-to-scalars-loop (cdr messages) (cdr types) map-dst)))
               (if (mm-failp rest) rest (cons msg rest))))
            (t :invalid)))))

;; A.6.1.2 messages_to_scalars(messages, message_types, api_id).
(defun mm-messages-to-scalars (messages message-types api-id)
  (let ((l (len messages)))
    (cond ((> l *mm-max-l*) :abort)
          ((or (not (equal (len message-types) l))
               (not (mm-valid-message-types message-types)))
           :invalid)
          (t (mm-messages-to-scalars-loop messages message-types (mm-map-dst api-id))))))

;; BBS-12 §4.1.2 messages_to_scalars(messages, api_id): ABORT if length(messages) > 2^64 - 1;
;; msg_scalar_i = hash_to_scalar(messages[i], map_dst). hash_to_scalar's ABORT propagates.
(defun mm-bbs12-messages-to-scalars-loop (messages map-dst)
  (if (endp messages)
      nil
    (let ((s (mm-hash-to-scalar (car messages) map-dst)))
      (if (eq s :abort)
          :abort
        (let ((rest (mm-bbs12-messages-to-scalars-loop (cdr messages) map-dst)))
          (if (eq rest :abort) :abort (cons s rest)))))))

(defun mm-bbs12-messages-to-scalars (messages api-id)
  (if (> (len messages) (- (expt 2 64) 1))
      :abort
    (mm-bbs12-messages-to-scalars-loop messages (mm-map-dst api-id))))

;; ---------------------------------------------------------------------------------------------
;; Properties of the loop

(defthm mm-len-of-map-dst
  (equal (len (mm-map-dst api-id))
         (+ 26 (len api-id))))

(in-theory (disable mm-map-dst))

(defthm mm-messages-to-scalars-loop-shape
  (let ((out (mm-messages-to-scalars-loop messages types map-dst)))
    (implies (not (mm-failp out))
             (and (true-listp out)
                  (equal (len out) (len messages))
                  (mm-valid-scalars out))))
  :hints (("Goal" :in-theory (enable mm-hash-to-scalar-range))))

;; Element t of a successful result: message t was accepted under type t, and the scalar is
;; that type's map of it.
(defthm mm-messages-to-scalars-loop-nth
  (let ((out (mm-messages-to-scalars-loop messages types map-dst)))
    (implies (and (not (mm-failp out))
                  (natp i)
                  (< i (len messages)))
             (and (mm-message-matches-type (nth i messages) (nth i types))
                  (equal (nth i out)
                         (mm-map-message (nth i messages) (nth i types) map-dst)))))
  :hints (("Goal" :induct (list (nth i messages) (nth i types)
                                (mm-messages-to-scalars-loop messages types map-dst)))))

(defthm mm-valid-scalars-nth
  (implies (and (mm-valid-scalars x)
                (natp i)
                (< i (len x)))
           (mm-canonical-scalar (nth i x))))

;; A successful loop with an OCTETS position did not abort, so map_dst is short.
(defthm mm-messages-to-scalars-loop-octets-dst
  (implies (and (not (mm-failp (mm-messages-to-scalars-loop messages types map-dst)))
                (natp i)
                (< i (len messages))
                (equal (nth i types) :octets))
           (<= (len map-dst) 255))
  :hints (("Goal" :use (mm-messages-to-scalars-loop-nth
                        mm-messages-to-scalars-loop-shape
                        (:instance mm-valid-scalars-nth
                                   (x (mm-messages-to-scalars-loop messages types map-dst))))
           :in-theory (disable mm-messages-to-scalars-loop-nth
                               mm-messages-to-scalars-loop-shape
                               mm-valid-scalars-nth
                               mm-messages-to-scalars-loop))))

;; A message not accepted under its type makes the loop fail.
(defthm mm-messages-to-scalars-loop-rejects
  (implies (and (natp i)
                (< i (len messages))
                (not (mm-message-matches-type (nth i messages) (nth i types))))
           (mm-failp (mm-messages-to-scalars-loop messages types map-dst)))
  :hints (("Goal" :use mm-messages-to-scalars-loop-nth
           :in-theory (disable mm-messages-to-scalars-loop-nth))))

;; With a short map_dst the loop never aborts.
(defthm mm-messages-to-scalars-loop-not-abort
  (implies (<= (len map-dst) 255)
           (not (equal (mm-messages-to-scalars-loop messages types map-dst) :abort))))

(defthm mm-messages-to-scalars-shape
  (let ((out (mm-messages-to-scalars messages message-types api-id)))
    (implies (not (mm-failp out))
             (and (true-listp out)
                  (equal (len out) (len messages))
                  (equal (len message-types) (len messages))
                  (mm-valid-message-types message-types)
                  (mm-valid-scalars out)
                  (mm-valid-message-vector out))))
  :hints (("Goal" :in-theory (disable mm-messages-to-scalars-loop))))

(defthm mm-messages-to-scalars-nth
  (let ((out (mm-messages-to-scalars messages message-types api-id)))
    (implies (and (not (mm-failp out))
                  (natp i)
                  (< i (len messages)))
             (and (mm-message-matches-type (nth i messages) (nth i message-types))
                  (equal (nth i out)
                         (mm-map-message (nth i messages) (nth i message-types)
                                         (mm-map-dst api-id))))))
  :hints (("Goal" :use (:instance mm-messages-to-scalars-loop-nth
                                  (types message-types) (map-dst (mm-map-dst api-id)))
           :in-theory (disable mm-messages-to-scalars-loop mm-messages-to-scalars-loop-nth
                               mm-message-matches-type mm-map-message))))

;; ---------------------------------------------------------------------------------------------
;; MM-3: SCALAR inputs are validated, never reduced; subsets use the original index.

;; MM-3 (rejection). Any SCALAR input that is not an integer in [0, r-1] (a non-integer,
;; a negative integer, or an integer >= r) makes messages_to_scalars return INVALID or ABORT.
(defthm mm-3-noncanonical-scalar-rejected
  (implies (and (natp i)
                (< i (len messages))
                (equal (nth i message-types) :scalar)
                (not (mm-canonical-scalar (nth i messages))))
           (mm-failp (mm-messages-to-scalars messages message-types api-id)))
  :hints (("Goal" :use (:instance mm-messages-to-scalars-nth)
           :in-theory (disable mm-messages-to-scalars-nth mm-messages-to-scalars))))

;; MM-3 (rejection, exact). It is INVALID whenever no ABORT can occur: L <= 2^64 - 2 and
;; Length(map_dst) <= 255 (Length(api_id) <= 229; the profile's api_id has 48 octets).
(defthm mm-3-noncanonical-scalar-invalid
  (implies (and (natp i)
                (< i (len messages))
                (equal (nth i message-types) :scalar)
                (not (mm-canonical-scalar (nth i messages)))
                (<= (len messages) *mm-max-l*)
                (<= (len api-id) 229))
           (equal (mm-messages-to-scalars messages message-types api-id)
                  :invalid))
  :hints (("Goal" :use (:instance mm-3-noncanonical-scalar-rejected)
           :in-theory (disable mm-3-noncanonical-scalar-rejected))))

;; MM-3 (no reduction). If messages_to_scalars returns a vector, every SCALAR input is a
;; canonical scalar and its output is that input, unchanged.
(defthm mm-3-never-reduces
  (let ((out (mm-messages-to-scalars messages message-types api-id)))
    (implies (and (not (mm-failp out))
                  (natp i)
                  (< i (len messages))
                  (equal (nth i message-types) :scalar))
             (and (mm-canonical-scalar (nth i messages))
                  (equal (nth i out) (nth i messages)))))
  :hints (("Goal" :use (:instance mm-messages-to-scalars-nth)
           :in-theory (disable mm-messages-to-scalars-nth mm-messages-to-scalars))))

(defthm mm-len-of-select
  (equal (len (mm-select x i)) (len i)))

;; MM-3 (subsets, the type). Entry b of select(message_types, I) is the type at the original
;; index I[b] (A.6.1.2: "the caller passes select(message_types, indexes)").
(defthm mm-3-select-type-at-original-index
  (implies (and (natp b)
                (< b (len idx)))
           (equal (nth b (mm-select types idx))
                  (nth (nth b idx) types))))

;; MM-3 (subsets, the check). Mapping a subset with select(message_types, I), element b is
;; checked against message_types[I[b]]: if it does not match that type, the map fails.
(defthm mm-3-subset-checked-at-original-index
  (implies (and (natp b)
                (< b (len sub))
                (not (mm-message-matches-type (nth b sub) (nth (nth b idx) types))))
           (mm-failp (mm-messages-to-scalars sub (mm-select types idx) api-id)))
  :hints (("Goal" :cases ((< b (len idx))))
          ("Subgoal 1" :use (:instance mm-messages-to-scalars-nth
                                       (messages sub)
                                       (message-types (mm-select types idx))
                                       (i b))
           :in-theory (disable mm-messages-to-scalars-nth mm-messages-to-scalars))))

;; valid_indexes bounds the length of I by L.
(defthm mm-valid-indexes-loop-len
  (implies (and (mm-valid-indexes-loop idx l)
                (integerp l)
                (consp idx))
           (<= (len idx) (- l (car idx))))
  :rule-classes nil)

(defthm mm-valid-indexes-len
  (implies (and (mm-valid-indexes idx l)
                (natp l))
           (<= (len idx) l))
  :rule-classes :linear
  :hints (("Goal" :use mm-valid-indexes-loop-len)))

(defthm mm-valid-indexes-loop-nth
  (implies (and (mm-valid-indexes-loop idx l)
                (natp b)
                (< b (len idx)))
           (and (natp (nth b idx))
                (< (nth b idx) l))))

(defthm mm-all-message-types-p-nth
  (implies (and (mm-all-message-types-p types)
                (natp i)
                (< i (len types)))
           (mm-message-type-p (nth i types))))

(defthm mm-all-message-types-p-of-select
  (implies (and (mm-all-message-types-p types)
                (mm-valid-indexes-loop idx (len types)))
           (mm-all-message-types-p (mm-select types idx))))

(local
 (defthm mm-messages-to-scalars-loop-of-select
   (implies (and (not (mm-failp (mm-messages-to-scalars-loop m types map-dst)))
                 (mm-valid-indexes-loop idx (len m)))
            (equal (mm-messages-to-scalars-loop (mm-select m idx) (mm-select types idx) map-dst)
                   (mm-select (mm-messages-to-scalars-loop m types map-dst) idx)))
   :hints (("Goal" :induct (mm-select m idx)
            :in-theory (disable mm-map-message))
           ("Subgoal *1/2" :use ((:instance mm-messages-to-scalars-loop-nth
                                            (messages m) (i (car idx)))
                                 (:instance mm-messages-to-scalars-loop-octets-dst
                                            (messages m) (i (car idx))))
            :in-theory (e/d (mm-map-message) (mm-messages-to-scalars-loop-nth
                                              mm-messages-to-scalars-loop-octets-dst))))))

;; MM-3 (subsets, the values). If the full vector m maps successfully and I is a valid index
;; vector, mapping the subset select(m, I) with select(message_types, I) gives the scalars
;; of m at I: the subset map agrees with the full map at the original indexes.
(defthm mm-3-subset-scalars-are-selected-scalars
  (implies (and (not (mm-failp (mm-messages-to-scalars m types api-id)))
                (mm-valid-indexes idx (len m)))
           (equal (mm-messages-to-scalars (mm-select m idx) (mm-select types idx) api-id)
                  (mm-select (mm-messages-to-scalars m types api-id) idx)))
  :hints (("Goal" :use ((:instance mm-valid-indexes-len (l (len m)))
                        (:instance mm-messages-to-scalars-loop-of-select
                                   (map-dst (mm-map-dst api-id))))
           :in-theory (disable mm-messages-to-scalars-loop mm-valid-indexes-len
                               mm-messages-to-scalars-loop-of-select))))

;; ---------------------------------------------------------------------------------------------
;; MM-2: binding for a fixed message_types

;; The first index at which x and y differ.
(defun mm-first-difference (x y)
  (cond ((endp x) 0)
        ((not (equal (car x) (car y))) 0)
        (t (+ 1 (mm-first-difference (cdr x) (cdr y))))))

(defthm mm-first-difference-differs
  (implies (and (true-listp x)
                (true-listp y)
                (equal (len x) (len y))
                (not (equal x y)))
           (and (natp (mm-first-difference x y))
                (< (mm-first-difference x y) (len x))
                (not (equal (nth (mm-first-difference x y) x)
                            (nth (mm-first-difference x y) y))))))

;; MM-2 (every difference). If two message vectors map to the same scalar vector under the
;; same message_types, then at every index where they differ the type is OCTETS, both
;; messages are octet strings, and hash_to_scalar collides on them under map_dst.
(defthm mm-2-difference-is-collision
  (implies (and (not (mm-failp (mm-messages-to-scalars m1 message-types api-id)))
                (equal (mm-messages-to-scalars m1 message-types api-id)
                       (mm-messages-to-scalars m2 message-types api-id))
                (natp i)
                (< i (len m1))
                (not (equal (nth i m1) (nth i m2))))
           (and (equal (nth i message-types) :octets)
                (mm-octetsp (nth i m1))
                (mm-octetsp (nth i m2))
                (equal (mm-hash-to-scalar (nth i m1) (mm-map-dst api-id))
                       (mm-hash-to-scalar (nth i m2) (mm-map-dst api-id)))))
  :hints (("Goal" :use ((:instance mm-messages-to-scalars-nth (messages m1))
                        (:instance mm-messages-to-scalars-nth (messages m2))
                        (:instance mm-messages-to-scalars-shape (messages m1))
                        (:instance mm-messages-to-scalars-shape (messages m2)))
           :in-theory (disable mm-messages-to-scalars-nth mm-messages-to-scalars-shape
                               mm-messages-to-scalars))))

;; MM-2. For a fixed message_types, if m1 and m2 map to the same scalar vector, then m1 = m2,
;; or at their first difference i = mm-first-difference(m1, m2) the type is OCTETS, m1[i] and
;; m2[i] are distinct octet strings, and hash_to_scalar(m1[i], map_dst) =
;; hash_to_scalar(m2[i], map_dst): an explicit collision of hash_to_scalar.
(defthm mm-2-binding
  (implies (and (true-listp m1)
                (true-listp m2)
                (not (mm-failp (mm-messages-to-scalars m1 message-types api-id)))
                (equal (mm-messages-to-scalars m1 message-types api-id)
                       (mm-messages-to-scalars m2 message-types api-id)))
           (or (equal m1 m2)
               (let ((i (mm-first-difference m1 m2)))
                 (and (natp i)
                      (< i (len message-types))
                      (equal (nth i message-types) :octets)
                      (mm-octetsp (nth i m1))
                      (mm-octetsp (nth i m2))
                      (not (equal (nth i m1) (nth i m2)))
                      (equal (mm-hash-to-scalar (nth i m1) (mm-map-dst api-id))
                             (mm-hash-to-scalar (nth i m2) (mm-map-dst api-id)))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance mm-2-difference-is-collision
                                   (i (mm-first-difference m1 m2)))
                        (:instance mm-messages-to-scalars-shape (messages m1))
                        (:instance mm-messages-to-scalars-shape (messages m2))
                        (:instance mm-first-difference-differs (x m1) (y m2)))
           :in-theory (disable mm-2-difference-is-collision mm-messages-to-scalars-shape
                               mm-first-difference-differs mm-messages-to-scalars
                               mm-first-difference))))

;; ---------------------------------------------------------------------------------------------
;; MM-1b (part): with every type OCTETS, the map is BBS-12's under the same api_id.

(defun mm-all-octets-p (types messages)
  (if (endp messages)
      t
    (and (eq (car types) :octets)
         (mm-octetsp (car messages))
         (mm-all-octets-p (cdr types) (cdr messages)))))

(local
 (defthm mm-all-octets-loop-is-bbs12-loop
   (implies (mm-all-octets-p types messages)
            (equal (mm-messages-to-scalars-loop messages types map-dst)
                   (mm-bbs12-messages-to-scalars-loop messages map-dst)))))

(local
 (defthm mm-all-octets-p-implies-all-message-types-p
   (implies (and (mm-all-octets-p types messages)
                 (equal (len types) (len messages)))
            (mm-all-message-types-p types))))

;; MM-1b. With L <= 2^64 - 2 messages, every one an octet string typed OCTETS,
;; messages_to_scalars is BBS-12's messages_to_scalars under the same api_id.
(defthm mm-1b-all-octets-is-bbs12-map
  (implies (and (mm-all-octets-p message-types messages)
                (equal (len message-types) (len messages))
                (<= (len messages) *mm-max-l*))
           (equal (mm-messages-to-scalars messages message-types api-id)
                  (mm-bbs12-messages-to-scalars messages api-id))))

;; ---------------------------------------------------------------------------------------------
;; disclosure_indexes returns valid, disjoint index vectors (used by ProofVerify, A.5.5.5).

(defun mm-all-at-least (x lo)
  (if (endp x)
      t
    (and (<= lo (car x))
         (mm-all-at-least (cdr x) lo))))

(local
 (defthm mm-valid-indexes-loop-of-cons
   (equal (mm-valid-indexes-loop (cons a x) l)
          (and (integerp a)
               (<= 0 a)
               (< a l)
               (or (endp x) (< a (car x)))
               (mm-valid-indexes-loop x l)))))

(local
 (defthm mm-all-at-least-weaken
   (implies (and (mm-all-at-least x lo)
                 (<= lo2 lo))
            (mm-all-at-least x lo2))))

(local
 (defthm mm-all-at-least-car
   (implies (and (mm-all-at-least x lo)
                 (consp x))
            (<= lo (car x)))
   :rule-classes :linear))

(local
 (defthm mm-disclosure-indexes-loop-shape
   (let ((res (mm-disclosure-indexes-loop ds tt)))
     (implies (and (natp tt)
                   (not (equal res :invalid)))
              (and (mm-valid-indexes-loop (car res) (+ tt (len ds)))
                   (mm-valid-indexes-loop (cadr res) (+ tt (len ds)))
                   (mm-all-at-least (car res) tt)
                   (mm-all-at-least (cadr res) tt)
                   (true-listp (car res))
                   (true-listp (cadr res)))))))

(local
 (defthm mm-not-member-when-all-at-least
   (implies (and (mm-all-at-least x lo)
                 (< a lo))
            (not (member-equal a x)))))

(local
 (defthm mm-intersectp-equal-of-cons-right
   (iff (intersectp-equal x (cons a y))
        (or (member-equal a x) (intersectp-equal x y)))))

(local
 (defthm mm-disclosure-indexes-loop-not-member-previous
   (let ((res (mm-disclosure-indexes-loop ds (+ 1 tt))))
     (implies (and (natp tt)
                   (not (equal res :invalid)))
              (and (not (member-equal tt (car res)))
                   (not (member-equal tt (cadr res))))))
   :hints (("Goal" :use (:instance mm-disclosure-indexes-loop-shape (tt (+ 1 tt)))
            :in-theory (disable mm-disclosure-indexes-loop-shape)))))

(local
 (defthm mm-disclosure-indexes-loop-disjoint
   (let ((res (mm-disclosure-indexes-loop ds tt)))
     (implies (and (natp tt)
                   (not (equal res :invalid)))
              (not (intersectp-equal (car res) (cadr res)))))
   :hints (("Goal" :induct (mm-disclosure-indexes-loop ds tt)))))

;; disclosure_indexes(message_disclosures, L) returns INVALID or two valid_indexes vectors
;; for L that are disjoint (A.6.1.4).
(defthm mm-disclosure-indexes-valid
  (let ((res (mm-disclosure-indexes message-disclosures l)))
    (implies (not (equal res :invalid))
             (and (mm-valid-indexes (car res) l)
                  (mm-valid-indexes (cadr res) l)
                  (mm-disjoint (car res) (cadr res))
                  (true-listp (car res))
                  (true-listp (cadr res)))))
  :hints (("Goal" :use (:instance mm-disclosure-indexes-loop-shape
                                  (ds message-disclosures) (tt 0))
           :in-theory (disable mm-disclosure-indexes-loop-shape))))

;; ---------------------------------------------------------------------------------------------
;; complement(I, L) (A.2.2) is the ascending vector of the integers in 0..L-1 not in I.

(local
 (defthm mm-complement-loop-shape
   (implies (and (natp x) (natp l))
            (and (mm-valid-indexes-loop (mm-complement-loop x l i) l)
                 (mm-all-at-least (mm-complement-loop x l i) x)))
   :hints (("Goal" :induct (mm-complement-loop x l i)))))

(local
 (defthm mm-complement-loop-member-gen
   (implies (and (natp x) (natp l))
            (iff (member-equal y (mm-complement-loop x l i))
                 (and (natp y)
                      (<= x y)
                      (< y l)
                      (not (member-equal y i)))))
   :hints (("Goal" :induct (mm-complement-loop x l i)))))

(defthm mm-complement-member
  (implies (natp l)
           (iff (member-equal y (mm-complement i l))
                (and (natp y)
                     (< y l)
                     (not (member-equal y i)))))
  :hints (("Goal" :use (:instance mm-complement-loop-member-gen (x 0))
           :in-theory (disable mm-complement-loop-member-gen))))

(defthm mm-complement-ascending
  (implies (natp l)
           (mm-valid-indexes-loop (mm-complement i l) l))
  :hints (("Goal" :use (:instance mm-complement-loop-shape (x 0)))))

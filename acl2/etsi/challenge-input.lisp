; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-6: the challenge input of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A), c_octs = serialize(c_arr) || ctx of ProofChallengeCalculate
; (A.5.7.5) with ctx = presentation_context(ph, commitments) (A.6.1.5), with points abstract
; (encoding.lisp).
;
; Theorems:
;  - cd6-decode-challenge-octets: a decoder recovers every input of ProofChallengeCalculate
;    from c_octs whenever ProofChallengeCalculate's checks pass;
;  - cd6-challenge-octets-injective: hence c_octs is injective in (disclosed_indexes,
;    disclosed_messages, A_bar, B_bar, D, T1, T2, domain, C_tildes, commitments,
;    commitment_indexes, ph) on the inputs ProofChallengeCalculate accepts. The counts R and N
;    are the lengths of the index vectors. PK, header, the generators, L and api_id enter the
;    hash only through domain and the DST, not through c_octs.
;  - cd6-presentation-context-injective: ctx alone is injective in (ph, commitments).

(in-package "ETSI-CD")

(include-book "encoding")
(local (include-book "arithmetic-5/top" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; The model

;; A.6.1.5 presentation_context(ph, commitments).
(defun presentation-context (ph commitments)
  (let ((n (len commitments)))
    (cond ((or (> (len ph) *u64-max*) (> n *u64-max*)) :abort)
          ((or (not (in-g1 commitments)) (not (nonidentity commitments))) :invalid)
          (t (append (i2osp (len ph) 8)
                     ph
                     (i2osp n 8)
                     (serialize (typed :g1 commitments)))))))

;; A.5.7.5, "FOR a IN 0 UP TO R - 1": the fields disclosed_indexes[a] (unsigned integer)
;; and disclosed_messages[a] (scalar), appended to c_arr in this order.
(defun disclosed-fields (disclosed-indexes disclosed-messages)
  (if (endp disclosed-indexes)
      nil
    (list* (cons :u64 (car disclosed-indexes))
           (cons :scalar (car disclosed-messages))
           (disclosed-fields (cdr disclosed-indexes) (cdr disclosed-messages)))))

;; A.5.7.5, "FOR b IN 0 UP TO N - 1": commitment_indexes[b] (unsigned integer),
;; commitments[b] and C_tildes[b] (points of G1).
(defun commitment-fields (commitment-indexes commitments c-tildes)
  (if (endp commitment-indexes)
      nil
    (list* (cons :u64 (car commitment-indexes))
           (cons :g1 (car commitments))
           (cons :g1 (car c-tildes))
           (commitment-fields (cdr commitment-indexes) (cdr commitments) (cdr c-tildes)))))

;; A.5.7.5 c_arr, typed by its field definitions: R, indexes and N are unsigned integers,
;; disclosed messages and domain are scalars, the rest points of G1.
(defun challenge-array (init-res disclosed-messages disclosed-indexes commitments
                                 commitment-indexes)
  (let ((a-bar (nth 0 init-res))
        (b-bar (nth 1 init-res))
        (d (nth 2 init-res))
        (t1 (nth 3 init-res))
        (t2 (nth 4 init-res))
        (domain (nth 5 init-res))
        (c-tildes (nth 6 init-res))
        (r (len disclosed-indexes))
        (n (len commitment-indexes)))
    (append (list (cons :u64 r))
            (disclosed-fields disclosed-indexes disclosed-messages)
            (list (cons :g1 a-bar) (cons :g1 b-bar) (cons :g1 d) (cons :g1 t1) (cons :g1 t2)
                  (cons :scalar domain) (cons :u64 n))
            (commitment-fields commitment-indexes commitments c-tildes))))

;; A.5.7.5 ProofChallengeCalculate up to the hash: returns c_octs, or :ABORT or :INVALID
;; where the procedure aborts or returns INVALID. init_res is the 7-tuple
;; (A_bar, B_bar, D, T1, T2, domain, C_tildes). The text concatenates serialize(c_arr) and
;; ctx without checking them; after the checks neither is INVALID (lemma
;; challenge-octets-parts-valid below), and the model returns :INVALID if one were.
(defun proof-challenge-octets (init-res disclosed-messages disclosed-indexes commitments
                                        commitment-indexes ph)
  (let ((a-bar (nth 0 init-res))
        (b-bar (nth 1 init-res))
        (d (nth 2 init-res))
        (t1 (nth 3 init-res))
        (t2 (nth 4 init-res))
        (domain (nth 5 init-res))
        (c-tildes (nth 6 init-res))
        (r (len disclosed-indexes))
        (n (len commitment-indexes)))
    (cond ((or (> r *u64-max*) (> n *u64-max*) (> (len ph) *u64-max*))
           :abort)
          ((or (not (equal (len disclosed-messages) r))
               (not (equal (len commitments) n))
               (not (equal (len c-tildes) n)))
           :invalid)
          ((or (not (valid-indexes disclosed-indexes (- (expt 2 64) 2)))
               (not (valid-indexes commitment-indexes (- (expt 2 64) 2)))
               (not (disjoint disclosed-indexes commitment-indexes)))
           :invalid)
          ((not (valid-scalars (append disclosed-messages (list domain))))
           :invalid)
          ((or (not (in-g1 (append (list a-bar b-bar d t1 t2) commitments c-tildes)))
               (not (nonidentity (append (list a-bar b-bar d) commitments))))
           :invalid)
          (t
           (let ((c-arr-octs (serialize (challenge-array init-res disclosed-messages
                                                         disclosed-indexes commitments
                                                         commitment-indexes)))
                 (ctx (presentation-context ph commitments)))
             (if (or (equal c-arr-octs :invalid)
                     (equal ctx :invalid)
                     (equal ctx :abort))
                 :invalid
               (append c-arr-octs ctx)))))))

;; The input types of A.5.7.5: init_res a 7-tuple whose C_tildes is a vector; the message,
;; index and commitment arguments vectors; ph an octet string.
(defun challenge-input-shape (init-res disclosed-messages disclosed-indexes commitments
                                       commitment-indexes ph)
  (and (true-listp init-res)
       (equal (len init-res) 7)
       (true-listp (nth 6 init-res))
       (true-listp disclosed-messages)
       (true-listp disclosed-indexes)
       (true-listp commitments)
       (true-listp commitment-indexes)
       (acl2::unsigned-byte-listp 8 ph)))

;; ---------------------------------------------------------------------------------------------
;; A decoder for c_octs (not part of the specification; it witnesses injectivity)

(defun read-disclosed (r rest)
  (if (zp r)
      (mv nil nil rest)
    (let* ((i (os2ip (take 8 rest)))
           (rest (nthcdr 8 rest))
           (m (os2ip (take *s-len* rest)))
           (rest (nthcdr *s-len* rest)))
      (mv-let (is ms rest)
        (read-disclosed (1- r) rest)
        (mv (cons i is) (cons m ms) rest)))))

(defun read-commitment-triples (n rest)
  (if (zp n)
      (mv nil nil nil rest)
    (let* ((j (os2ip (take 8 rest)))
           (rest (nthcdr 8 rest))
           (c (octets-to-point-e1 (take *p-len* rest)))
           (rest (nthcdr *p-len* rest))
           (ct (octets-to-point-e1 (take *p-len* rest)))
           (rest (nthcdr *p-len* rest)))
      (mv-let (js cs cts rest)
        (read-commitment-triples (1- n) rest)
        (mv (cons j js) (cons c cs) (cons ct cts) rest)))))

;; Returns (list init-res disclosed-messages disclosed-indexes commitments
;; commitment-indexes ph).
(defun decode-challenge-octets (c-octs)
  (let* ((r (os2ip (take 8 c-octs)))
         (rest (nthcdr 8 c-octs)))
    (mv-let (disclosed-indexes disclosed-messages rest)
      (read-disclosed r rest)
      (let* ((a-bar (octets-to-point-e1 (take *p-len* rest)))
             (rest (nthcdr *p-len* rest))
             (b-bar (octets-to-point-e1 (take *p-len* rest)))
             (rest (nthcdr *p-len* rest))
             (d (octets-to-point-e1 (take *p-len* rest)))
             (rest (nthcdr *p-len* rest))
             (t1 (octets-to-point-e1 (take *p-len* rest)))
             (rest (nthcdr *p-len* rest))
             (t2 (octets-to-point-e1 (take *p-len* rest)))
             (rest (nthcdr *p-len* rest))
             (domain (os2ip (take *s-len* rest)))
             (rest (nthcdr *s-len* rest))
             (n (os2ip (take 8 rest)))
             (rest (nthcdr 8 rest)))
        (mv-let (commitment-indexes commitments c-tildes rest)
          (read-commitment-triples n rest)
          ;; ctx: I2OSP(Length(ph), 8) || ph || ...; the rest of ctx repeats N and the
          ;; commitments.
          (let* ((ph-len (os2ip (take 8 rest)))
                 (ph (take ph-len (nthcdr 8 rest))))
            (list (list a-bar b-bar d t1 t2 domain c-tildes)
                  disclosed-messages
                  disclosed-indexes
                  commitments
                  commitment-indexes
                  ph)))))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas

;; Elements of valid index vectors fit in 8 octets.
(local
 (defun u64-listp (x)
   (if (endp x)
       t
     (and (natp (car x))
          (< (car x) (expt 2 64))
          (u64-listp (cdr x))))))

(local
 (defthm u64-listp-when-valid-indexes-loop
   (implies (and (valid-indexes-loop i l)
                 (<= l (expt 2 64)))
            (u64-listp i))))

(local
 (defthm os2ip-of-i2osp-u64
   (implies (and (natp x) (< x (expt 2 64)))
            (equal (os2ip (i2osp x 8)) x))))

(local
 (defthm serialize-of-disclosed-fields
   (implies (and (u64-listp is)
                 (valid-scalars ms)
                 (equal (len ms) (len is)))
            (not (equal (serialize (disclosed-fields is ms)) :invalid)))))

(local
 (defthm serialize-of-commitment-fields
   (implies (and (u64-listp js)
                 (in-g1 cs)
                 (in-g1 cts)
                 (equal (len cs) (len js))
                 (equal (len cts) (len js)))
            (not (equal (serialize (commitment-fields js cs cts)) :invalid)))))

(local
 (defthm read-disclosed-of-serialize
   (implies (and (u64-listp is)
                 (valid-scalars ms)
                 (true-listp is)
                 (true-listp ms)
                 (equal (len ms) (len is)))
            (equal (read-disclosed (len is) (append (serialize (disclosed-fields is ms)) more))
                   (mv is ms more)))
   :hints (("Goal" :induct (disclosed-fields is ms)))))

(local
 (defthm read-commitment-triples-of-serialize
   (implies (and (u64-listp js)
                 (in-g1 cs)
                 (in-g1 cts)
                 (true-listp js)
                 (true-listp cs)
                 (true-listp cts)
                 (equal (len cs) (len js))
                 (equal (len cts) (len js)))
            (equal (read-commitment-triples
                    (len js) (append (serialize (commitment-fields js cs cts)) more))
                   (mv js cs cts more)))
   :hints (("Goal" :induct (commitment-fields js cs cts)))))

(local
 (defthm consp-of-serialize-disclosed-fields
   (implies (not (equal (serialize (disclosed-fields is ms)) :invalid))
            (equal (consp (serialize (disclosed-fields is ms)))
                   (consp is)))))

(local
 (defthm consp-of-serialize-commitment-fields
   (implies (not (equal (serialize (commitment-fields js cs cts)) :invalid))
            (equal (consp (serialize (commitment-fields js cs cts)))
                   (consp js)))))

(local
 (defthm consp-of-serialize-typed-g1
   (implies (not (equal (serialize (typed :g1 cs)) :invalid))
            (equal (consp (serialize (typed :g1 cs)))
                   (consp cs)))))

(local
 (defthm list-of-7-nths
   (implies (and (true-listp x)
                 (equal (len x) 7))
            (equal (list (car x) (nth 1 x) (nth 2 x) (nth 3 x) (nth 4 x) (nth 5 x) (nth 6 x))
                   x))
   :rule-classes nil
   :hints (("Goal" :expand ((nth 1 x) (nth 2 x) (nth 3 x) (nth 4 x) (nth 5 x) (nth 6 x)
                            (len x) (len (cdr x)) (len (cddr x)) (len (cdddr x))
                            (len (cddddr x)) (len (cdr (cddddr x)))
                            (len (cddr (cddddr x))) (len (cdddr (cddddr x))))))))

;; ---------------------------------------------------------------------------------------------
;; CD-6 theorems

;; After the checks of ProofChallengeCalculate, serialize(c_arr) and ctx are octet strings.
(defthm challenge-octets-parts-valid
  (let ((res (proof-challenge-octets init-res disclosed-messages disclosed-indexes
                                     commitments commitment-indexes ph)))
    (implies (and (challenge-input-shape init-res disclosed-messages disclosed-indexes
                                         commitments commitment-indexes ph)
                  (not (equal res :abort))
                  (not (equal res :invalid)))
             (acl2::unsigned-byte-listp 8 res))))

;; The decoder recovers every input from c_octs.
(defthm cd6-decode-challenge-octets
  (let ((res (proof-challenge-octets init-res disclosed-messages disclosed-indexes
                                     commitments commitment-indexes ph)))
    (implies (and (challenge-input-shape init-res disclosed-messages disclosed-indexes
                                         commitments commitment-indexes ph)
                  (not (equal res :abort))
                  (not (equal res :invalid)))
             (equal (decode-challenge-octets res)
                    (list init-res disclosed-messages disclosed-indexes commitments
                          commitment-indexes ph))))
  :hints (("Goal" :use ((:instance list-of-7-nths (x init-res))))))

;; c_octs is injective on the inputs ProofChallengeCalculate accepts.
(defthm cd6-challenge-octets-injective
  (let ((res1 (proof-challenge-octets init-res1 disclosed-messages1 disclosed-indexes1
                                      commitments1 commitment-indexes1 ph1))
        (res2 (proof-challenge-octets init-res2 disclosed-messages2 disclosed-indexes2
                                      commitments2 commitment-indexes2 ph2)))
    (implies (and (challenge-input-shape init-res1 disclosed-messages1 disclosed-indexes1
                                         commitments1 commitment-indexes1 ph1)
                  (challenge-input-shape init-res2 disclosed-messages2 disclosed-indexes2
                                         commitments2 commitment-indexes2 ph2)
                  (not (equal res1 :abort))
                  (not (equal res1 :invalid))
                  (equal res1 res2))
             (and (equal init-res1 init-res2)
                  (equal disclosed-messages1 disclosed-messages2)
                  (equal disclosed-indexes1 disclosed-indexes2)
                  (equal commitments1 commitments2)
                  (equal commitment-indexes1 commitment-indexes2)
                  (equal ph1 ph2))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd6-decode-challenge-octets
                                   (init-res init-res1)
                                   (disclosed-messages disclosed-messages1)
                                   (disclosed-indexes disclosed-indexes1)
                                   (commitments commitments1)
                                   (commitment-indexes commitment-indexes1)
                                   (ph ph1))
                        (:instance cd6-decode-challenge-octets
                                   (init-res init-res2)
                                   (disclosed-messages disclosed-messages2)
                                   (disclosed-indexes disclosed-indexes2)
                                   (commitments commitments2)
                                   (commitment-indexes commitment-indexes2)
                                   (ph ph2)))
           :in-theory (disable cd6-decode-challenge-octets proof-challenge-octets
                               decode-challenge-octets challenge-input-shape))))

;; ---------------------------------------------------------------------------------------------
;; ctx alone (A.6.1.5): injective in (ph, commitments)

(defun read-points-unchecked (n rest)
  (if (zp n)
      nil
    (cons (octets-to-point-e1 (take *p-len* rest))
          (read-points-unchecked (1- n) (nthcdr *p-len* rest)))))

;; A decoder for ctx (not part of the specification): (list ph commitments).
(defun decode-presentation-context (ctx)
  (let* ((ph-len (os2ip (take 8 ctx)))
         (ph (take ph-len (nthcdr 8 ctx)))
         (rest (nthcdr ph-len (nthcdr 8 ctx)))
         (n (os2ip (take 8 rest)))
         (commitments (read-points-unchecked n (nthcdr 8 rest))))
    (list ph commitments)))

(local
 (defthm read-points-unchecked-of-serialize
   (implies (and (in-g1 cs)
                 (true-listp cs))
            (equal (read-points-unchecked (len cs) (append (serialize (typed :g1 cs)) more))
                   cs))))

(local
 (defthm read-points-unchecked-of-serialize-nil
   (implies (and (in-g1 cs)
                 (true-listp cs))
            (equal (read-points-unchecked (len cs) (serialize (typed :g1 cs)))
                   cs))
   :hints (("Goal" :use ((:instance read-points-unchecked-of-serialize (more nil)))
            :in-theory (disable read-points-unchecked-of-serialize)))))

(defthm cd6-decode-presentation-context
  (let ((ctx (presentation-context ph commitments)))
    (implies (and (acl2::unsigned-byte-listp 8 ph)
                  (true-listp commitments)
                  (not (equal ctx :abort))
                  (not (equal ctx :invalid)))
             (equal (decode-presentation-context ctx)
                    (list ph commitments)))))

(defthm cd6-presentation-context-injective
  (let ((ctx1 (presentation-context ph1 commitments1))
        (ctx2 (presentation-context ph2 commitments2)))
    (implies (and (acl2::unsigned-byte-listp 8 ph1)
                  (true-listp commitments1)
                  (acl2::unsigned-byte-listp 8 ph2)
                  (true-listp commitments2)
                  (not (equal ctx1 :abort))
                  (not (equal ctx1 :invalid))
                  (equal ctx1 ctx2))
             (and (equal ph1 ph2)
                  (equal commitments1 commitments2))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd6-decode-presentation-context
                                   (ph ph1) (commitments commitments1))
                        (:instance cd6-decode-presentation-context
                                   (ph ph2) (commitments commitments2)))
           :in-theory (disable cd6-decode-presentation-context presentation-context
                               decode-presentation-context))))

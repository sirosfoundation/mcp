; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-7 (b): the index bookkeeping of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A: A.2.2 complement, position, select; A.6.1.4 disclosure_indexes;
; A.5.3.1.1, A.5.7.2, A.5.7.4), and Recompute in original-index form (vectors indexed by
; original message index).
;
; Theorems:
;  - cd7-disclosure-indexes-states: disclosure_indexes(message_disclosures, L) returns
;    disclosed_indexes = the t < L with state DISCLOSE and commitment_indexes = the t < L with
;    state COMMIT, both ascending (mm-disclosure-indexes-valid);
;  - cd7-committed-are-undisclosed: C_idx ⊆ J = complement(D_idx, L) (A.5.3.1.1);
;  - cd7-len-complement: Length(complement(D_idx, L)) = L - R, so ProofVerify's check
;    Length(m_hats) = L - R (A.5.5.5) says U = Length(undisclosed_indexes), and ProofVerifyInit's
;    complement(disclosed_indexes, R + U) is complement(D_idx, L) (cd7-verify-undisclosed);
;  - cd7-position-of-committed-index: for every b < N, commitment_indexes[b] occurs exactly
;    once in undisclosed_indexes, at k = position(undisclosed_indexes, commitment_indexes[b])
;    < U (A.5.3.1.3: "the presentation proof reuses ... the proof response at index k");
;  - cd7-expand-at-index: original-index vectors: entry I[k] of cd7-expand(v, I, L) is v[k]
;    (so m_hats[k] is the entry mhat[u_k] for the k-th undisclosed index u_k);
;  - cd7-select-of-expand: select(cd7-expand(v, I, L), I) = v (on the first Length(I) entries);
;  - cd7-recompute-original-index-form: the spec-form Recompute (cd7-recompute, A.5.7.4) equals
;    its original-index form (cd7-recompute-original-index: T1, T2 and C_tildes written with
;    vectors indexed by original message index and sums over the disclosed and the undisclosed
;    indexes), with mhat = cd7-expand(m_hats, J, L) and dv = cd7-expand(disclosed_messages,
;    D_idx, L), whenever the index checks of ProofVerifyInit pass.

(in-package "ETSI-CD")

(include-book "recompute")
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Valid index vectors are duplicate-free and bounded

(defthm cd7-valid-indexes-loop-member
  (implies (and (mm-valid-indexes-loop i l)
                (member-equal x i))
           (and (natp x) (< x l)))
  :rule-classes nil)

(local
 (defthm not-member-below-car
   (implies (and (mm-valid-indexes-loop i l)
                 (rationalp x)
                 (consp i)
                 (< x (car i)))
            (not (member-equal x i)))))

(defthm cd7-valid-indexes-loop-no-duplicates
  (implies (mm-valid-indexes-loop i l)
           (no-duplicatesp-equal i)))

;; ---------------------------------------------------------------------------------------------
;; disclosure_indexes (A.6.1.4)

(local
 (defthm disclosure-indexes-loop-members
   (let ((res (mm-disclosure-indexes-loop ds tt)))
     (implies (and (natp tt)
                   (not (equal res :invalid)))
              (and (iff (member-equal x (car res))
                        (and (natp x) (<= tt x) (< x (+ tt (len ds)))
                             (equal (nth (- x tt) ds) :disclose)))
                   (iff (member-equal x (cadr res))
                        (and (natp x) (<= tt x) (< x (+ tt (len ds)))
                             (equal (nth (- x tt) ds) :commit))))))
   :hints (("Goal" :induct (mm-disclosure-indexes-loop ds tt)
            :expand ((:free (n) (nth n ds)))))))

;; disclosure_indexes returns, as disclosed_indexes, the indexes t < L with state DISCLOSE,
;; and as commitment_indexes those with state COMMIT (ascending and disjoint by
;; mm-disclosure-indexes-valid).
(defthm cd7-disclosure-indexes-states
  (let ((res (mm-disclosure-indexes message-disclosures l)))
    (implies (not (equal res :invalid))
             (and (iff (member-equal x (car res))
                       (and (natp x) (< x l)
                            (equal (nth x message-disclosures) :disclose)))
                  (iff (member-equal x (cadr res))
                       (and (natp x) (< x l)
                            (equal (nth x message-disclosures) :commit))))))
  :hints (("Goal" :use (:instance disclosure-indexes-loop-members
                                  (ds message-disclosures) (tt 0))
           :in-theory (disable disclosure-indexes-loop-members))))

;; ---------------------------------------------------------------------------------------------
;; complement (A.2.2) and its length

(local
 (defthm intersectp-when-common-member
   (implies (and (member-equal x a) (member-equal x b))
            (intersectp-equal a b))))

;; A.5.3.1.1: a committed index is undisclosed, C_idx ⊆ J.
(defthm cd7-committed-are-undisclosed
  (implies (and (mm-valid-indexes-loop commitment-indexes l)
                (mm-disjoint disclosed-indexes commitment-indexes)
                (natp l)
                (member-equal x commitment-indexes))
           (member-equal x (mm-complement disclosed-indexes l)))
  :hints (("Goal" :use ((:instance cd7-valid-indexes-loop-member (i commitment-indexes))
                        (:instance mm-complement-member (y x) (i disclosed-indexes)))
           :in-theory (disable mm-complement mm-complement-member))))

(local
 (defthm complement-loop-snoc
   (implies (and (natp x) (natp l) (<= x l))
            (equal (mm-complement-loop x (+ 1 l) d)
                   (append (mm-complement-loop x l d)
                           (if (member-equal l d) nil (list l)))))
   :hints (("Goal" :induct (mm-complement-loop x l d)))))

;; The number of entries of d that are naturals below l.
(defun cd7-count-below (d l)
  (cond ((endp d) 0)
        ((and (natp (car d)) (< (car d) l)) (+ 1 (cd7-count-below (cdr d) l)))
        (t (cd7-count-below (cdr d) l))))

(local
 (defthm count-below-snoc
   (implies (and (natp l) (no-duplicatesp-equal d))
            (equal (cd7-count-below d (+ 1 l))
                   (+ (cd7-count-below d l) (if (member-equal l d) 1 0))))))

(local
 (defun nat-ind (l)
   (if (zp l) 0 (nat-ind (- l 1)))))

(local
 (defthm complement-snoc
   (implies (natp l)
            (equal (mm-complement d (+ 1 l))
                   (append (mm-complement d l)
                           (if (member-equal l d) nil (list l)))))
   :hints (("Goal" :use (:instance complement-loop-snoc (x 0))
            :in-theory (disable complement-loop-snoc)))))

(local
 (defthm complement-0
   (equal (mm-complement d 0) nil)))

(local
 (defthm count-below-0
   (equal (cd7-count-below d 0) 0)))

(local
 (defthm len-complement-step
   (implies (natp l)
            (equal (len (mm-complement d (+ 1 l)))
                   (+ (len (mm-complement d l))
                      (if (member-equal l d) 0 1))))
   :hints (("Goal" :in-theory (disable mm-complement)))))

(local
 (defthm len-complement-count
   (implies (and (natp l) (no-duplicatesp-equal d))
            (equal (len (mm-complement d l))
                   (- l (cd7-count-below d l))))
   :hints (("Goal" :induct (nat-ind l)
            :in-theory (disable mm-complement mm-complement-loop cd7-count-below
                                len-complement-step))
           ("Subgoal *1/2" :use ((:instance count-below-snoc (l (- l 1)))
                                 (:instance len-complement-step (l (- l 1))))))))

(local
 (defthm count-below-when-valid
   (implies (mm-valid-indexes-loop d l)
            (equal (cd7-count-below d l) (len d)))))

(local (in-theory (disable mm-complement)))

;; Length(complement(D, L)) = L - Length(D) for a valid index vector D.
(defthm cd7-len-complement
  (implies (and (mm-valid-indexes-loop d l)
                (natp l))
           (equal (len (mm-complement d l))
                  (- l (len d))))
  :hints (("Goal" :in-theory (disable mm-complement))))

;; ProofVerifyInit's L = R + U (U = Length(m_hats)) is ProofVerify's L when ProofVerify's check
;; Length(m_hats) = L - R passed, so both use undisclosed_indexes = complement(D_idx, L).
(defthm cd7-verify-undisclosed
  (implies (and (equal (len m-hats) (- l (len disclosed-indexes)))
                (acl2-numberp l))
           (equal (mm-complement disclosed-indexes (+ (len disclosed-indexes) (len m-hats)))
                  (mm-complement disclosed-indexes l))))

(defthm cd7-complement-no-duplicates
  (implies (natp l)
           (no-duplicatesp-equal (mm-complement d l)))
  :hints (("Goal" :use ((:instance cd7-valid-indexes-loop-no-duplicates
                                   (i (mm-complement d l)))
                        (:instance mm-complement-ascending (i d))))))

;; ---------------------------------------------------------------------------------------------
;; position (A.2.2)

(defthm cd7-position-of-member
  (implies (member-equal x i)
           (and (< (cd7-position i x) (len i))
                (equal (nth (cd7-position i x) i) x)))
  :rule-classes ((:rewrite) (:linear :corollary (implies (member-equal x i)
                                                         (< (cd7-position i x) (len i))))))

(defthm cd7-position-of-nth
  (implies (and (no-duplicatesp-equal i)
                (natp k)
                (< k (len i)))
           (equal (cd7-position i (nth k i)) k)))

(defthm natp-of-cd7-position
  (natp (cd7-position i x))
  :rule-classes :type-prescription)

;; A.5.7.2, A.5.7.4: for every b < N, commitment_indexes[b] occurs exactly once in
;; undisclosed_indexes = complement(D_idx, L), at k = position(undisclosed_indexes,
;; commitment_indexes[b]) < U, whenever the index checks pass.
(defthm cd7-position-of-committed-index
  (let* ((j (mm-complement disclosed-indexes l))
         (tb (nth b commitment-indexes))
         (k (cd7-position j tb)))
    (implies (and (mm-valid-indexes-loop commitment-indexes l)
                  (mm-disjoint disclosed-indexes commitment-indexes)
                  (natp l)
                  (natp b)
                  (< b (len commitment-indexes)))
             (and (member-equal tb j)
                  (no-duplicatesp-equal j)
                  (< k (len j))
                  (equal (nth k j) tb))))
  :hints (("Goal" :use (:instance cd7-committed-are-undisclosed
                                  (x (nth b commitment-indexes))))))

;; ---------------------------------------------------------------------------------------------
;; Original-index vectors

;; The vector of length L, indexed by original message index, with v[k] at index I[k] and 0
;; at the indexes not in I. The original-index form of Recompute (below) indexes the responses
;; mhat and the disclosed values dv this way: mhat[u_k] = m_hats[k], dv[i_a] =
;; disclosed_messages[a]; their other entries are never read (cd7-recompute-original-index
;; reads mhat only at undisclosed and dv only at disclosed indexes).
(defun cd7-expand-loop (v i x l)
  (declare (xargs :measure (nfix (- (nfix l) (nfix x)))))
  (if (or (not (natp x)) (not (natp l)) (>= x l))
      nil
    (cons (if (member-equal x i) (nth (cd7-position i x) v) 0)
          (cd7-expand-loop v i (+ 1 x) l))))

(defun cd7-expand (v i l)
  (cd7-expand-loop v i 0 l))

(local
 (defun expand-ind (x y)
   (declare (xargs :measure (nfix y)))
   (if (zp y) x (expand-ind (+ 1 x) (- y 1)))))

(local
 (defthm nth-of-expand-loop
   (implies (and (natp x) (natp l) (natp y) (< (+ x y) l))
            (equal (nth y (cd7-expand-loop v i x l))
                   (if (member-equal (+ x y) i)
                       (nth (cd7-position i (+ x y)) v)
                     0)))
   :hints (("Goal" :induct (expand-ind x y)
            :expand ((cd7-expand-loop v i x l))))))

(defthm cd7-nth-of-expand
  (implies (and (natp l) (natp y) (< y l))
           (equal (nth y (cd7-expand v i l))
                  (if (member-equal y i)
                      (nth (cd7-position i y) v)
                    0)))
  :hints (("Goal" :use (:instance nth-of-expand-loop (x 0))
           :in-theory (disable nth-of-expand-loop cd7-expand-loop))))

(local
 (defthm len-of-expand-loop
   (implies (and (natp x) (natp l))
            (equal (len (cd7-expand-loop v i x l))
                   (nfix (- l x))))))

(defthm cd7-len-of-expand
  (implies (natp l)
           (equal (len (cd7-expand v i l)) l)))

(defthm true-listp-of-cd7-expand
  (true-listp (cd7-expand v i l)))

(local (in-theory (disable cd7-expand cd7-expand-loop)))

(local
 (defthm member-of-nth
   (implies (and (natp k) (< k (len i)))
            (member-equal (nth k i) i))))

;; The documented convention: entry I[k] of the original-index vector is v[k].
(defthm cd7-expand-at-index
  (implies (and (mm-valid-indexes-loop i l)
                (natp l)
                (natp k)
                (< k (len i)))
           (equal (nth (nth k i) (cd7-expand v i l))
                  (nth k v)))
  :hints (("Goal" :use (:instance mm-valid-indexes-loop-nth (idx i) (b k)))))

(defthm cd7-nth-of-select
  (implies (and (natp k)
                (< k (len i)))
           (equal (nth k (mm-select x i))
                  (nth (nth k i) x))))

(defthm true-listp-of-mm-select
  (true-listp (mm-select x i)))

;; select(cd7-expand(v, I, L), I) is v (its first Length(I) entries).
(defthm cd7-select-of-expand
  (implies (and (mm-valid-indexes-loop i l)
                (natp l))
           (equal (mm-select (cd7-expand v i l) i)
                  (take (len i) v)))
  :hints (("Goal" :use ((:functional-instance
                         acl2::equal-by-nths
                         (acl2::equal-by-nths-hyp
                          (lambda () (and (mm-valid-indexes-loop i l) (natp l))))
                         (acl2::equal-by-nths-lhs
                          (lambda () (mm-select (cd7-expand v i l) i)))
                         (acl2::equal-by-nths-rhs
                          (lambda () (take (len i) v))))))
          ("Subgoal 1" :in-theory (disable cd7-expand))))

;; The dot product reads one scalar per point.
(local
 (defthm dot-acc-of-take
   (implies (equal n (len ps))
            (equal (cd7-recompute-dot-acc acc ps (take n xs))
                   (cd7-recompute-dot-acc acc ps xs)))))

(defthm cd7-recompute-dot-of-take
  (implies (equal n (len ps))
           (equal (cd7-recompute-dot ps (take n xs))
                  (cd7-recompute-dot ps xs))))

(local
 (defthm dot-acc-of-true-list-fix
   (equal (cd7-recompute-dot-acc acc ps (true-list-fix xs))
          (cd7-recompute-dot-acc acc ps xs))))

(defthm cd7-recompute-dot-of-true-list-fix
  (equal (cd7-recompute-dot ps (true-list-fix xs))
         (cd7-recompute-dot ps xs)))

;; ---------------------------------------------------------------------------------------------
;; Recompute in original-index form

;; The commitment values, for b = 0, ..., N - 1:
;;   Ct[b] = Y0 * mhat[t_b] + Y1 * shat[b] - C[b] * c
;; with TS = (t_0, ..., t_(N-1)), SHAT and COMMITMENTS (the C[b]) vectors of length N, and MHAT
;; indexed by original index. The point is the first argument: (cd7-g1-smul P s) = P * s.
(defun cd7-recompute-original-index-ct (ts shat commitments mhat c y0 y1)
  (if (endp ts)
      nil
    (cons (cd7-g1-add (cd7-g1-add (cd7-g1-smul y0 (nth (car ts) mhat))
                                  (cd7-g1-smul y1 (car shat)))
                      (cd7-g1-neg (cd7-g1-smul (car commitments) c)))
          (cd7-recompute-original-index-ct (cdr ts) (cdr shat) (cdr commitments) mhat c
                                           y0 y1))))

;; T1 and T2 in original-index form:
;;   bVisible = P1 + Q1 * domain + ∑ i ∈ disc, H[i] * dv[i]
;;   T1 = Bbar * c + Abar * ehat + Dbar * r1hat
;;   T2 = bVisible * c + Dbar * r3hat + ∑ j ∈ discᶜ, H[j] * mhat[j]
;; with H[t] = msg_generators[t] (the generator of message t), disc the disclosed indexes as
;; an ascending vector, discᶜ = complement(disc, L), dv and mhat vectors of length L indexed
;; by original index. The sums run over the indexes in ascending order (the order of dot).
(defun cd7-recompute-original-index (p1 q1 h y0 y1 domain disc dv ts l a-bar b-bar d c e-hat
                                        r1-hat r3-hat mhat shat commitments)
  (let* ((undisc (mm-complement disc l))
         (t1 (cd7-g1-add (cd7-g1-add (cd7-g1-smul b-bar c) (cd7-g1-smul a-bar e-hat))
                         (cd7-g1-smul d r1-hat)))
         (bvis (cd7-g1-add (cd7-g1-add p1 (cd7-g1-smul q1 domain))
                           (cd7-recompute-dot (mm-select h disc) (mm-select dv disc))))
         (t2 (cd7-g1-add (cd7-g1-add (cd7-g1-smul bvis c) (cd7-g1-smul d r3-hat))
                         (cd7-recompute-dot (mm-select h undisc) (mm-select mhat undisc))))
         (ct (cd7-recompute-original-index-ct ts shat commitments mhat c y0 y1)))
    (list t1 t2 ct)))

(local
 (defthm intersectp-of-cdr
   (implies (intersectp-equal a (cdr b))
            (intersectp-equal a b))))

(local
 (defthm committed-subset-of-undisclosed
   (implies (and (mm-valid-indexes-loop ts l)
                 (mm-disjoint disc ts)
                 (natp l))
            (subsetp-equal ts (mm-complement disc l)))
   :hints (("Goal" :induct (len ts))
           ("Subgoal *1/1" :use ((:instance cd7-committed-are-undisclosed
                                            (x (car ts)) (commitment-indexes ts)
                                            (disclosed-indexes disc)))
            :in-theory (disable cd7-committed-are-undisclosed)))))

(local
 (defthm c-tildes-is-original-index-ct-subset
   (implies (and (subsetp-equal ts (mm-complement disc l))
                 (natp l))
            (equal (cd7-recompute-c-tildes ts commitments s-hats (mm-complement disc l) m-hats
                                           c y0 y1)
                   (cd7-recompute-original-index-ct ts s-hats commitments
                                                    (cd7-expand m-hats (mm-complement disc l) l)
                                                    c y0 y1)))
   :hints (("Goal" :induct (cd7-recompute-original-index-ct ts s-hats commitments mhat c y0 y1)
            :in-theory (disable mm-complement-member))
           ("Subgoal *1/2" :use ((:instance mm-complement-member
                                            (y (car ts)) (i disc)))))))

(local
 (defthm c-tildes-is-original-index-ct
   (implies (and (mm-valid-indexes-loop ts l)
                 (mm-disjoint disc ts)
                 (natp l))
            (equal (cd7-recompute-c-tildes ts commitments s-hats (mm-complement disc l) m-hats
                                           c y0 y1)
                   (cd7-recompute-original-index-ct ts s-hats commitments
                                                    (cd7-expand m-hats (mm-complement disc l) l)
                                                    c y0 y1)))
   :hints (("Goal" :in-theory (disable mm-valid-indexes-loop mm-disjoint)))))

;; CD-7 (b). The spec-form Recompute of ProofVerifyInit (A.5.7.4) is Recompute in
;; original-index form, with dv = cd7-expand(disclosed_messages,
;; disclosed_indexes, L), t = commitment_indexes, mhat = cd7-expand(m_hats,
;; undisclosed_indexes, L), whenever ProofVerifyInit's index checks pass (valid_indexes of
;; both vectors for L = R + U, and disjoint).
(defthm cd7-recompute-original-index-form
  (let* ((m-hats (nth 6 proof))
         (l (+ (len disclosed-indexes) (len m-hats)))
         (undisclosed-indexes (mm-complement disclosed-indexes l)))
    (implies (and (mm-valid-indexes disclosed-indexes l)
                  (mm-valid-indexes commitment-indexes l)
                  (mm-disjoint disclosed-indexes commitment-indexes))
             (equal (cd7-recompute p1 q1 msg-generators y0 y1 domain disclosed-messages
                                   disclosed-indexes commitment-indexes proof)
                    (cd7-recompute-original-index
                     p1 q1 msg-generators y0 y1 domain
                     disclosed-indexes
                     (cd7-expand disclosed-messages disclosed-indexes l)
                     commitment-indexes
                     l
                     (nth 0 proof) (nth 1 proof) (nth 2 proof) (nth 10 proof)
                     (nth 3 proof) (nth 4 proof) (nth 5 proof)
                     (cd7-expand m-hats undisclosed-indexes l)
                     (nth 9 proof) (nth 8 proof)))))
  :hints (("Goal" :in-theory (disable cd7-expand cd7-recompute-dot))))

;; The theorem above is a statement about the model, not a simplification to use elsewhere.
(in-theory (disable cd7-recompute-original-index-form cd7-expand))

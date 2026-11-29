; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The dot product of A.2.2 over the Z_r-module of module.lisp, in the shape the model of the
; ETSI profile "BBS with Committed Disclosures" (TS 119 476-2 Annex A) uses
; (cd7-def-recompute, cd7/recompute.lisp): dot(P, x) = P[0] * x[0] + ... + P[n-1] * x[n-1],
; accumulated left to right, Identity for the empty vector.
;
; Functions (def-m-fn: an instance of the module gets its own copy, module-transfer.lisp):
;   m-dot-acc, m-dot      the dot product (the bodies of NAME-DOT-ACC, NAME-DOT of
;                         cd7-def-recompute);
;   m-p-listp             every element is a point;
;   m-points-scale        (P[0] * c, ..., P[n-1] * c).
; Scalar vectors (no module operations): m-scalars-add (pointwise +), m-scalars-scale
; (pointwise * c), m-scalars-mod (pointwise mod r), m-responses (the body of cd7-responses,
; cd7/prover.lisp: (tilde_i + x_i c) mod r), m-index-listp (naturals below L).
;
; Theorems:
;  - shape:           m-p-of-m-dot-acc, m-p-of-m-dot;
;  - accumulator:     m-dot-acc-is-add (dot_acc(acc, P, x) = acc + dot(P, x)),
;                     m-dot-when-not-consp, m-dot-when-consp (the right fold), m-dot-of-cons;
;  - scalar vectors:  m-dot-of-scalars-add, m-dot-of-scalars-scale, m-dot-of-scalars-mod,
;                     m-dot-of-responses (dot(P, responses(t, x, c)) = dot(P, t) + dot(P, x) * c);
;  - point vectors:   m-dot-of-points-scale, m-dot-of-append;
;  - the disclosure split (mm-select, mm-complement of mm/messages.lisp), :rule-classes nil:
;      m-dot-split                 dot(H, m) = dot(select(H, D), select(m, D))
;                                              + dot(select(H, U), select(m, U)),
;                                  U = complement(D, len(H)), D distinct naturals < len(H);
;      m-dot-split-valid-indexes   the same for valid_indexes(D, len(H)) (A.6.1.4);
;      m-dot-split-disclosed       the same for D the disclosed indexes returned by
;                                  disclosure_indexes(message_disclosures, len(H)) (A.6.1.4).
;    The split needs no hypothesis on H or m: every term of a dot product is a point.
; The scalar-vector theorems need the points to be points (m-p-listp), the scalars integers
; (integer-listp) and the scalar vectors at least as long as the point vector.

(in-package "ETSI-CD")

(include-book "module-normalize")
(include-book "../mm/messages")
(local (include-book "std/lists/nthcdr" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Functions

;; A.2.2 dot, the accumulation of P[1] * x[1], ... onto ACC.
(def-m-fn m-dot-acc (acc ps xs)
  (if (endp ps)
      acc
    (m-dot-acc (m-add acc (m-smul (car ps) (car xs))) (cdr ps) (cdr xs))))

;; A.2.2 dot(P, x).
(def-m-fn m-dot (ps xs)
  (if (endp ps)
      (m-id)
    (m-dot-acc (m-smul (car ps) (car xs)) (cdr ps) (cdr xs))))

(def-m-fn m-p-listp (ps)
  (if (endp ps)
      t
    (and (m-p (car ps))
         (m-p-listp (cdr ps)))))

(def-m-fn m-points-scale (ps c)
  (if (endp ps)
      nil
    (cons (m-smul (car ps) c)
          (m-points-scale (cdr ps) c))))

(defun m-scalars-add (xs ys)
  (if (endp xs)
      nil
    (cons (+ (car xs) (car ys))
          (m-scalars-add (cdr xs) (cdr ys)))))

(defun m-scalars-scale (xs c)
  (if (endp xs)
      nil
    (cons (* (car xs) c)
          (m-scalars-scale (cdr xs) c))))

(defun m-scalars-mod (xs)
  (if (endp xs)
      nil
    (cons (mod (car xs) *m-r*)
          (m-scalars-mod (cdr xs)))))

;; The body of cd7-responses (cd7/prover.lisp): (tildes[i] + xs[i] c) mod r.
(defun m-responses (tildes xs c)
  (if (endp xs)
      nil
    (cons (mod (+ (car tildes) (* (car xs) c)) *m-r*)
          (m-responses (cdr tildes) (cdr xs) c))))

;; Every element of I is a natural below L.
(defun m-index-listp (i l)
  (if (endp i)
      t
    (and (natp (car i))
         (< (car i) l)
         (m-index-listp (cdr i) l))))

;; The induction of dot over three vectors.
(defun m-dot-induct (ps xs ys)
  (if (endp ps)
      (list xs ys)
    (m-dot-induct (cdr ps) (cdr xs) (cdr ys))))

;; ---------------------------------------------------------------------------------------------
;; Shape and the accumulator

(def-m-lemma m-p-of-m-dot-acc
  (implies (m-p acc)
           (m-p (m-dot-acc acc ps xs))))

(def-m-lemma m-p-of-m-dot
  (m-p (m-dot ps xs)))

(local
 (defthm m-dot-acc-of-add
   (implies (and (m-p a) (m-p b))
            (equal (m-dot-acc (m-add a b) ps xs)
                   (m-add a (m-dot-acc b ps xs))))
   :hints (("Goal" :induct (m-dot-acc b ps xs)))))

(def-m-lemma m-dot-acc-is-add
  (implies (m-p acc)
           (equal (m-dot-acc acc ps xs)
                  (m-add acc (m-dot ps xs))))
  :hints (("Goal" :expand ((m-dot ps xs)
                           (m-dot-acc acc ps xs)))))

;; m-dot is not recursive, so ACL2 would always open it; the next rules replace it.
(in-theory (disable m-dot m-dot-acc))

(def-m-lemma m-dot-when-not-consp
  (implies (not (consp ps))
           (equal (m-dot ps xs) (m-id)))
  :hints (("Goal" :expand ((m-dot ps xs)))))

(def-m-lemma m-dot-when-consp
  (implies (consp ps)
           (equal (m-dot ps xs)
                  (m-add (m-smul (car ps) (car xs)) (m-dot (cdr ps) (cdr xs)))))
  :hints (("Goal" :expand ((m-dot ps xs)))))

(def-m-lemma m-dot-of-cons
  (equal (m-dot (cons p ps) xs)
         (m-add (m-smul p (car xs)) (m-dot ps (cdr xs)))))

;; ---------------------------------------------------------------------------------------------
;; Scalar vectors

(def-m-lemma m-dot-of-scalars-add
  (implies (and (m-p-listp ps)
                (integer-listp xs)
                (integer-listp ys)
                (<= (len ps) (len xs))
                (<= (len ps) (len ys)))
           (equal (m-dot ps (m-scalars-add xs ys))
                  (m-add (m-dot ps xs) (m-dot ps ys))))
  :hints (("Goal" :induct (m-dot-induct ps xs ys))))

(def-m-lemma m-dot-of-scalars-scale
  (implies (and (m-p-listp ps)
                (integer-listp xs)
                (integerp c)
                (<= (len ps) (len xs)))
           (equal (m-dot ps (m-scalars-scale xs c))
                  (m-smul (m-dot ps xs) c)))
  :hints (("Goal" :induct (m-dot-induct ps xs xs))))

(def-m-lemma m-dot-of-scalars-mod
  (implies (and (integer-listp xs)
                (<= (len ps) (len xs)))
           (equal (m-dot ps (m-scalars-mod xs))
                  (m-dot ps xs)))
  :hints (("Goal" :induct (m-dot-induct ps xs xs))))

;; The responses of ProofFinalize (A.5.7.3): dot(P, ((t_i + x_i c) mod r)_i)
;; = dot(P, t) + dot(P, x) * c.
(def-m-lemma m-dot-of-responses
  (implies (and (m-p-listp ps)
                (integer-listp tildes)
                (integer-listp xs)
                (integerp c)
                (<= (len ps) (len tildes))
                (<= (len ps) (len xs)))
           (equal (m-dot ps (m-responses tildes xs c))
                  (m-add (m-dot ps tildes) (m-smul (m-dot ps xs) c))))
  :hints (("Goal" :induct (m-dot-induct ps tildes xs))))

;; ---------------------------------------------------------------------------------------------
;; Point vectors

(def-m-lemma m-dot-of-points-scale
  (implies (and (m-p-listp ps)
                (integer-listp xs)
                (integerp c)
                (<= (len ps) (len xs)))
           (equal (m-dot (m-points-scale ps c) xs)
                  (m-smul (m-dot ps xs) c)))
  :hints (("Goal" :induct (m-dot-induct ps xs xs))))

(def-m-lemma m-dot-of-append
  (implies (equal (len ps1) (len xs1))
           (equal (m-dot (append ps1 ps2) (append xs1 xs2))
                  (m-add (m-dot ps1 xs1) (m-dot ps2 xs2))))
  :hints (("Goal" :induct (m-dot-induct ps1 xs1 xs1))))

;; ---------------------------------------------------------------------------------------------
;; The disclosure split
;;
;; Proof: with term(i) = H[i] * m[i] and S(I) = dot(select(H, I), select(m, I)) =
;; sum_{i in I} term(i), S(I) = term(a) + S(I - a) for a in I and I distinct; complement(D, L)
;; = complement(D', L) - a for D = (a . D'); so by induction on D,
;; S(D) + S(complement(D, L)) = S(complement((), L)) = S(0, ..., L-1) = dot(H, m).

;; term(i), kept closed in the proof so that the normalizer sees it as one point.
(local
 (defun m-dot-term (h m i)
   (m-smul (nth i h) (nth i m))))

(local
 (defthm m-p-of-m-dot-term
   (m-p (m-dot-term h m i))))

(local
 (defun m-dsel (h m i)
   (if (endp i)
       (m-id)
     (m-add (m-dot-term h m (car i)) (m-dsel h m (cdr i))))))

(local
 (defthm m-p-of-m-dsel
   (m-p (m-dsel h m i))))

(local
 (defthm m-dot-of-selects-is-dsel
   (equal (m-dot (mm-select h i) (mm-select m i))
          (m-dsel h m i))))

(local (in-theory (disable m-dot-term)))

(local
 (defthm m-dsel-of-remove-when-not-member
   (implies (not (member-equal a i))
            (equal (m-dsel h m (remove-equal a i))
                   (m-dsel h m i)))))

;; S(I) = term(a) + S(I - a).
(local
 (defthm m-dsel-remove
   (implies (and (member-equal a i)
                 (no-duplicatesp-equal i))
            (equal (m-dsel h m i)
                   (m-add (m-dot-term h m a) (m-dsel h m (remove-equal a i)))))
   :rule-classes nil))

(local
 (defthm m-complement-loop-of-cons
   (equal (mm-complement-loop x l (cons a d))
          (remove-equal a (mm-complement-loop x l d)))))

(local
 (defthm m-complement-loop-of-atom
   (implies (and (syntaxp (not (equal d ''nil)))
                 (not (consp d)))
            (equal (mm-complement-loop x l d)
                   (mm-complement-loop x l nil)))))

(local
 (defthm m-complement-loop-lower-bound
   (implies (and (natp x) (integerp y) (< y x))
            (not (member-equal y (mm-complement-loop x l d))))))

(local
 (defthm m-no-duplicates-of-complement-loop
   (no-duplicatesp-equal (mm-complement-loop x l d))))

;; A substitution step of the induction, with variables for the terms.
(local
 (defthm m-dot-split-step
   (implies (and (m-p f) (m-p s1) (m-p q) (m-p c) (m-p r)
                 (equal c (m-add f q))
                 (equal (m-add s1 c) r))
            (equal (m-add (m-add f s1) q) r))
   :rule-classes nil))

(local
 (defthm m-dsel-split
   (implies (and (m-index-listp d l)
                 (no-duplicatesp-equal d)
                 (natp l))
            (equal (m-add (m-dsel h m d) (m-dsel h m (mm-complement d l)))
                   (m-dsel h m (mm-complement nil l))))
   :hints (("Goal" :induct (m-index-listp d l)
            :in-theory (disable mm-complement-loop))
           ("Subgoal *1/2"
            :use ((:instance m-dsel-remove
                             (a (car d)) (i (mm-complement (cdr d) l)))
                  (:instance m-dot-split-step
                             (f (m-dot-term h m (car d)))
                             (s1 (m-dsel h m (cdr d)))
                             (q (m-dsel h m (remove-equal (car d)
                                                          (mm-complement (cdr d) l))))
                             (c (m-dsel h m (mm-complement (cdr d) l)))
                             (r (m-dsel h m (mm-complement nil l))))
                  (:instance mm-complement-member (y (car d)) (i (cdr d))))
            :in-theory (disable mm-complement-loop mm-complement-member)))))

(local
 (defthm m-nthcdr-of-1+
   (implies (natp n)
            (equal (nthcdr (+ 1 n) x)
                   (cdr (nthcdr n x))))))

;; S(x, ..., L-1) = dot(H[x..], m[x..]) for L = len(H).
(local
 (defthm m-dsel-of-range
   (implies (and (natp x) (equal l (len h)))
            (equal (m-dsel h m (mm-complement-loop x l nil))
                   (m-dot (nthcdr x h) (nthcdr x m))))
   :hints (("Goal" :induct (mm-complement-loop x l nil)
            :in-theory (enable m-dot-term)))))

(def-m-lemma m-dot-split
  (implies (and (m-index-listp d (len h))
                (no-duplicatesp-equal d))
           (equal (m-dot h m)
                  (m-add (m-dot (mm-select h d) (mm-select m d))
                         (m-dot (mm-select h (mm-complement d (len h)))
                                (mm-select m (mm-complement d (len h)))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance m-dsel-split (l (len h)))
                        (:instance m-dsel-of-range (x 0) (l (len h))))
           :in-theory (disable m-dsel-split m-dsel-of-range))))

;; valid_indexes(D, L) (A.6.1.4): ascending naturals below L.
(local
 (defthm m-valid-indexes-loop-lower-bound
   (implies (and (mm-valid-indexes-loop i l)
                 (consp i)
                 (integerp y)
                 (< y (car i)))
            (not (member-equal y i)))))

(local
 (defthm m-valid-indexes-loop-facts
   (implies (mm-valid-indexes-loop i l)
            (and (m-index-listp i l)
                 (no-duplicatesp-equal i)))
   :hints (("Goal" :induct (mm-valid-indexes-loop i l))
           ("Subgoal *1/2" :use (:instance m-valid-indexes-loop-lower-bound
                                           (i (cdr i)) (y (car i)))))))

(def-m-lemma m-dot-split-valid-indexes
  (implies (mm-valid-indexes d (len h))
           (equal (m-dot h m)
                  (m-add (m-dot (mm-select h d) (mm-select m d))
                         (m-dot (mm-select h (mm-complement d (len h)))
                                (mm-select m (mm-complement d (len h)))))))
  :rule-classes nil
  :hints (("Goal" :use (m-dot-split
                        (:instance m-valid-indexes-loop-facts (i d) (l (len h)))))))

;; D = the disclosed indexes of disclosure_indexes(message_disclosures, len(H)).
(def-m-lemma m-dot-split-disclosed
  (let ((d (car (mm-disclosure-indexes message-disclosures (len h)))))
    (implies (not (equal (mm-disclosure-indexes message-disclosures (len h)) :invalid))
             (equal (m-dot h m)
                    (m-add (m-dot (mm-select h d) (mm-select m d))
                           (m-dot (mm-select h (mm-complement d (len h)))
                                  (mm-select m (mm-complement d (len h))))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance m-dot-split-valid-indexes
                                   (d (car (mm-disclosure-indexes message-disclosures
                                                                  (len h)))))
                        (:instance mm-disclosure-indexes-valid (l (len h))))
           :in-theory (disable mm-disclosure-indexes))))

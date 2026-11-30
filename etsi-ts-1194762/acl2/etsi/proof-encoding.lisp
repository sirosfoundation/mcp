; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-5: the proof encoding of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A), valid_proof_tuple, proof_to_octets (A.6.2.4.5) and octets_to_proof
; (A.6.2.4.6), with points abstract (encoding.lisp).
;
; Theorems (P = 48, S = 32):
;  - cd5-length: |proof_to_octets(p)| = 8 + 3P + (4+U)S + N(P+S) for every valid tuple p;
;  - cd5-decode-encode: octets_to_proof(proof_to_octets(p)) = p for every valid tuple p;
;  - cd5-encode-decode: proof_to_octets(octets_to_proof(s)) = s for every accepted octet
;    string s: every octet of an accepted string belongs to the encoding of its parse;
;  - cd5-decode-valid: an accepted string decodes to a valid proof tuple;
;  - cd5-decode-count, cd5-decode-length: an accepted string has the length of the formula,
;    with N its 8-octet prefix and U the number of m_hats of its parse;
;  - cd5-encode-injective, cd5-decode-injective: the parse is unique;
;  - cd5-trailing-octets-not-same-proof, cd5-missing-octets-not-same-proof: appending a
;    nonempty octet string to an encoding, or truncating it, never decodes to the same proof;
;  - cd5-trailing-octets-rejected, cd5-missing-octets-rejected: it is rejected (INVALID)
;    whenever the number of octets added or removed is not a multiple of S. (When it is a
;    multiple of S, the result can be a different valid parse with another U: the encoding
;    does not carry U, A.6.2.4.5.)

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

;; A.6.2.4.5 valid_proof_tuple(proof). A parsed proof is the 11-tuple
;;   (A_bar, B_bar, D, e_hat, r1_hat, r3_hat, m_hats, N, commitments, s_hats, challenge),
;; a true list of length 11. The tuple's field types (N a non-negative integer; m_hats,
;; commitments and s_hats vectors) are implicit in the text; they are checked here.
(defun valid-proof-tuple (proof)
  (and (true-listp proof)
       (equal (len proof) 11)                           ; IF Length(proof) != 11
       (let ((a-bar (nth 0 proof))
             (b-bar (nth 1 proof))
             (d (nth 2 proof))
             (e-hat (nth 3 proof))
             (r1-hat (nth 4 proof))
             (r3-hat (nth 5 proof))
             (m-hats (nth 6 proof))
             (n (nth 7 proof))
             (commitments (nth 8 proof))
             (s-hats (nth 9 proof))
             (challenge (nth 10 proof)))
         (let ((u (len m-hats)))
           (and (natp n)
                (true-listp m-hats)
                (true-listp commitments)
                (true-listp s-hats)
                (not (or (> n (- (expt 2 64) 2))
                         (> u (- (expt 2 64) 2))
                         (> n u)
                         (not (equal (len commitments) n))
                         (not (equal (len s-hats) n))))
                (let ((points (append (list a-bar b-bar d) commitments))
                      (scalars (append (list e-hat r1-hat r3-hat) m-hats s-hats
                                       (list challenge))))
                  (and (in-g1 points)
                       (nonidentity points)
                       (valid-scalars scalars)
                       (disjoint scalars (list 0)))))))))

;; A.6.2.4.5 proof_to_octets(proof).
(defun proof-to-octets (proof)
  (if (not (valid-proof-tuple proof))
      :invalid
    (let ((a-bar (nth 0 proof))
          (b-bar (nth 1 proof))
          (d (nth 2 proof))
          (e-hat (nth 3 proof))
          (r1-hat (nth 4 proof))
          (r3-hat (nth 5 proof))
          (m-hats (nth 6 proof))
          (n (nth 7 proof))
          (commitments (nth 8 proof))
          (s-hats (nth 9 proof))
          (challenge (nth 10 proof)))
      (append (i2osp n 8)
              (serialize (list (cons :g1 a-bar) (cons :g1 b-bar) (cons :g1 d)
                               (cons :scalar e-hat) (cons :scalar r1-hat)
                               (cons :scalar r3-hat)))
              (serialize (typed :scalar m-hats))
              (serialize (typed :g1 commitments))
              (serialize (typed :scalar s-hats))
              (i2osp challenge *s-len*)))))

;; The loops of A.6.2.4.6. The cursor `offset` of the text is represented by the suffix
;; rest = proof_octets[offset..total-1]; the slice proof_octets[offset..offset+n-1] is
;; (take n rest) and advancing offset by n is (nthcdr n rest). A slice that would run past
;; the end fails ("A parser MUST nevertheless reject a failed slice or read rather than
;; interpreting missing bytes as zero"). Each returns (mv ok values rest).

;; A.6.2.4.6, "// Points" and "// Commitments": k reads of decode_G1(slice, FALSE).
(defun read-points (k rest)
  (if (zp k)
      (mv t nil rest)
    (if (< (len rest) *p-len*)
        (mv nil nil rest)
      (let ((x (decode-g1 (take *p-len* rest) nil)))
        (if (null x)                                    ; X is INVALID
            (mv nil nil rest)
          (mv-let (ok xs rest2)
            (read-points (1- k) (nthcdr *p-len* rest))
            (if ok
                (mv t (cons x xs) rest2)
              (mv nil nil rest))))))))

;; A.6.2.4.6, "// Responses" and the s_hats loop: k reads of OS2IP(slice), each checked with
;; nonzero_scalar.
(defun read-scalars (k rest)
  (if (zp k)
      (mv t nil rest)
    (if (< (len rest) *s-len*)
        (mv nil nil rest)
      (let ((x (os2ip (take *s-len* rest))))
        (if (not (nonzero-scalar x))
            (mv nil nil rest)
          (mv-let (ok xs rest2)
            (read-scalars (1- k) (nthcdr *s-len* rest))
            (if ok
                (mv t (cons x xs) rest2)
              (mv nil nil rest))))))))

;; A.6.2.4.6 octets_to_proof, "// Dimensions": (mv ok N U), ok NIL where the text returns
;; INVALID.
(defun proof-dimensions (proof-octets)
  (let* ((total (len proof-octets))
         (minimum (+ 8 (* 3 *p-len*) (* 4 *s-len*))))
    (if (< total minimum)
        (mv nil 0 0)
      (let ((n (os2ip (take 8 proof-octets))))
        (if (or (> n (- (expt 2 64) 2))
                (> n (floor (- total minimum) (+ *p-len* *s-len*))))
            (mv nil 0 0)
          (let* ((base (+ minimum (* n (+ *p-len* *s-len*))))
                 (remaining (- total base)))
            (if (not (equal (mod remaining *s-len*) 0))
                (mv nil 0 0)
              (let ((u (/ remaining *s-len*)))
                (if (or (> u (- (expt 2 64) 2))
                        (> n u))
                    (mv nil 0 0)
                  (mv t n u))))))))))

;; A.6.2.4.6 octets_to_proof(proof_octets).
(defun octets-to-proof (proof-octets)
  (mv-let (ok n u)
    (proof-dimensions proof-octets)                     ; // Dimensions
    (if (not ok)
        :invalid
      (let ((rest (nthcdr 8 proof-octets)))             ; offset = 8
        (mv-let (ok points rest)
          (read-points 3 rest)                          ; // Points
          (if (not ok)
              :invalid
            (mv-let (ok responses rest)
              (read-scalars (+ 3 u) rest)               ; // Responses
              (if (not ok)
                  :invalid
                (mv-let (ok commitments rest)
                  (read-points n rest)                  ; // Commitments
                  (if (not ok)
                      :invalid
                    (mv-let (ok s-hats rest)
                      (read-scalars n rest)
                      (if (not ok)
                          :invalid
                        ;; // Challenge
                        (if (< (len rest) *s-len*)
                            :invalid
                          (let ((challenge (os2ip (take *s-len* rest))))
                            (if (not (nonzero-scalar challenge))
                                :invalid
                              (let ((rest (nthcdr *s-len* rest)))
                                (if (consp rest)        ; offset != total
                                    :invalid
                                  (let* ((m-hats (take u (nthcdr 3 responses)))
                                         (proof (list (nth 0 points)
                                                      (nth 1 points)
                                                      (nth 2 points)
                                                      (nth 0 responses)
                                                      (nth 1 responses)
                                                      (nth 2 responses)
                                                      m-hats
                                                      n
                                                      commitments
                                                      s-hats
                                                      challenge)))
                                    (if (not (valid-proof-tuple proof))
                                        :invalid
                                      proof)))))))))))))))))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: the dimensions

(local
 (defthm floor-lower-80
   (implies (and (natp n) (natp u))
            (<= n (floor (+ (* 80 n) (* 32 u)) 80)))))

(local
 (defthm mod-32-of-times-32
   (implies (integerp u)
            (equal (mod (* 32 u) 32) 0))))

(local
 (defthm proof-dimensions-when-length
   (implies (and (natp n)
                 (natp u)
                 (<= n u)
                 (<= u (- (expt 2 64) 2))
                 (equal (os2ip (take 8 s)) n)
                 (equal (len s) (+ 280 (* 80 n) (* 32 u))))
            (equal (proof-dimensions s)
                   (mv t n u)))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable floor mod natp-of-os2ip os2ip-upper-bound
                                       unsigned-byte-p-of-os2ip)))))

;; Accepted dimensions determine the length: total = minimum + N(P+S) + U*S.
(local
 (defthm proof-dimensions-sound
   (let ((res (proof-dimensions s)))
     (implies (car res)
              (and (natp (mv-nth 1 res))
                   (natp (mv-nth 2 res))
                   (<= (mv-nth 1 res) (mv-nth 2 res))
                   (<= (mv-nth 1 res) (- (expt 2 64) 2))
                   (<= (mv-nth 2 res) (- (expt 2 64) 2))
                   (equal (len s)
                          (+ 280 (* 80 (mv-nth 1 res)) (* 32 (mv-nth 2 res)))))))
   :rule-classes ((:forward-chaining :trigger-terms ((car (proof-dimensions s)))))))

(local
 (defthm proof-dimensions-n
   (implies (car (proof-dimensions s))
            (equal (mv-nth 1 (proof-dimensions s))
                   (os2ip (take 8 s))))))

(local (in-theory (disable proof-dimensions)))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: the reading loops

;; The scalars of a valid vector that avoids 0 are nonzero.
(local
 (defun nonzero-scalars (x)
   (if (endp x)
       t
     (and (nonzero-scalar (car x))
          (nonzero-scalars (cdr x))))))

(local
 (defthm valid-scalars-when-nonzero-scalars
   (implies (nonzero-scalars x)
            (valid-scalars x))))

(local
 (defthm nonzero-scalars-when-valid-and-disjoint
   (implies (and (valid-scalars x)
                 (not (member-equal 0 x)))
            (nonzero-scalars x))))

(local
 (defthm read-points-of-serialize
   (implies (and (in-g1 xs)
                 (nonidentity xs)
                 (true-listp xs)
                 (equal k (len xs)))
            (equal (read-points k (append (serialize (typed :g1 xs)) more))
                   (mv t xs more)))))

(local
 (defthm read-scalars-of-serialize
   (implies (and (nonzero-scalars xs)
                 (true-listp xs)
                 (equal k (len xs)))
            (equal (read-scalars k (append (serialize (typed :scalar xs)) more))
                   (mv t xs more)))))

(local
 (defthm read-points-sound
   (let ((res (read-points k rest)))
     (implies (mv-nth 0 res)
              (and (in-g1 (mv-nth 1 res))
                   (nonidentity (mv-nth 1 res))
                   (true-listp (mv-nth 1 res))
                   (equal (len (mv-nth 1 res)) (nfix k))
                   (equal (append (serialize (typed :g1 (mv-nth 1 res)))
                                  (mv-nth 2 res))
                          rest))))))

(local
 (defthm read-scalars-sound
   (let ((res (read-scalars k rest)))
     (implies (and (mv-nth 0 res)
                   (acl2::unsigned-byte-listp 8 rest))
              (and (valid-scalars (mv-nth 1 res))
                   (true-listp (mv-nth 1 res))
                   (equal (len (mv-nth 1 res)) (nfix k))
                   (equal (append (serialize (typed :scalar (mv-nth 1 res)))
                                  (mv-nth 2 res))
                          rest))))))

(local
 (defthm read-points-rest-bytes
   (implies (acl2::unsigned-byte-listp 8 rest)
            (acl2::unsigned-byte-listp 8 (mv-nth 2 (read-points k rest))))))

(local
 (defthm read-scalars-rest-bytes
   (implies (acl2::unsigned-byte-listp 8 rest)
            (acl2::unsigned-byte-listp 8 (mv-nth 2 (read-scalars k rest))))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: the encoding as a concatenation of five serialized vectors

(local
 (defthm intersectp-equal-of-singleton
   (iff (intersectp-equal x (list a))
        (member-equal a x))))

(local
 (defthm member-equal-of-append
   (iff (member-equal a (append x y))
        (or (member-equal a x) (member-equal a y)))))

(local
 (defthm typed-of-cons
   (equal (typed type (cons x xs))
          (cons (cons type x) (typed type xs)))))

(local
 (defthm proof-to-octets-alt
   (implies (valid-proof-tuple p)
            (equal (proof-to-octets p)
                   (append (i2osp (nth 7 p) 8)
                           (serialize (typed :g1 (list (nth 0 p) (nth 1 p) (nth 2 p))))
                           (serialize (typed :scalar (list* (nth 3 p) (nth 4 p) (nth 5 p)
                                                            (nth 6 p))))
                           (serialize (typed :g1 (nth 8 p)))
                           (serialize (typed :scalar (nth 9 p)))
                           (i2osp (nth 10 p) *s-len*))))))

(local
 (defthm list-of-nths-when-len-11
   (implies (and (true-listp p)
                 (equal (len p) 11))
            (equal (list (car p) (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p)
                         (nth 6 p) (nth 7 p) (nth 8 p) (nth 9 p) (nth 10 p))
                   p))
   :hints (("Goal" :expand ((nth 0 p) (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p)
                            (nth 6 p) (nth 7 p) (nth 8 p) (nth 9 p) (nth 10 p)
                            (len p) (len (cdr p)) (len (cddr p)) (len (cdddr p))
                            (len (cddddr p)) (len (cdr (cddddr p)))
                            (len (cddr (cddddr p))) (len (cdddr (cddddr p)))
                            (len (cddddr (cddddr p))) (len (cdr (cddddr (cddddr p))))
                            (len (cddr (cddddr (cddddr p)))))))))

(local
 (defthm valid-proof-tuple-forward
   (implies (valid-proof-tuple p)
            (and (true-listp p)
                 (equal (len p) 11)))
   :rule-classes :forward-chaining))

;; ---------------------------------------------------------------------------------------------
;; CD-5 theorems

;; The length formula of A.6.2.4.5: length(proof) = 8 + 3P + (4 + U)S + N(P + S).
(defthm cd5-length
  (implies (valid-proof-tuple p)
           (equal (len (proof-to-octets p))
                  (+ 8
                     (* 3 *p-len*)
                     (* (+ 4 (len (nth 6 p))) *s-len*)
                     (* (nth 7 p) (+ *p-len* *s-len*))))))

(local
 (defthm decode-of-encoding-form
   (implies (valid-proof-tuple (list a b d e r1 r3 mh n cs sh c))
            (equal (octets-to-proof
                    (append (i2osp n 8)
                            (serialize (typed :g1 (list a b d)))
                            (serialize (typed :scalar (list* e r1 r3 mh)))
                            (serialize (typed :g1 cs))
                            (serialize (typed :scalar sh))
                            (i2osp c *s-len*)))
                   (list a b d e r1 r3 mh n cs sh c)))
   :hints (("Goal" :use ((:instance proof-dimensions-when-length
                                    (u (len mh))
                                    (s (append (i2osp n 8)
                                               (serialize (typed :g1 (list a b d)))
                                               (serialize (typed :scalar (list* e r1 r3 mh)))
                                               (serialize (typed :g1 cs))
                                               (serialize (typed :scalar sh))
                                               (i2osp c *s-len*)))))
            :in-theory (disable typed serialize typed-of-cons)))))

;; octets_to_proof inverts proof_to_octets on valid proof tuples.
(defthm cd5-decode-encode
  (implies (valid-proof-tuple p)
           (equal (octets-to-proof (proof-to-octets p))
                  p))
  :hints (("Goal" :use ((:instance decode-of-encoding-form
                                   (a (nth 0 p)) (b (nth 1 p)) (d (nth 2 p))
                                   (e (nth 3 p)) (r1 (nth 4 p)) (r3 (nth 5 p))
                                   (mh (nth 6 p)) (n (nth 7 p)) (cs (nth 8 p))
                                   (sh (nth 9 p)) (c (nth 10 p))))
           :in-theory (disable decode-of-encoding-form octets-to-proof valid-proof-tuple
                               typed serialize typed-of-cons))))


;; ---------------------------------------------------------------------------------------------
;; Lemmas for the converse

(local
 (defthm list-of-3-nths
   (implies (and (true-listp x)
                 (equal (len x) 3))
            (equal (list (car x) (nth 1 x) (nth 2 x))
                   x))
   :hints (("Goal" :expand ((nth 1 x) (nth 2 x) (len x) (len (cdr x)) (len (cddr x))
                            (len (cdddr x)))))))

(local
 (defthm list*-of-3-nths-and-rest
   (implies (and (true-listp x)
                 (equal (len x) (+ 3 u))
                 (natp u))
            (equal (list* (car x) (nth 1 x) (nth 2 x) (take u (nthcdr 3 x)))
                   x))
   :rule-classes nil
   :hints (("Goal" :expand ((nth 1 x) (nth 2 x) (nthcdr 3 x) (nthcdr 2 (cdr x))
                            (nthcdr 1 (cddr x)) (len x) (len (cdr x)) (len (cddr x)))))))

(local
 (defthm take-when-nthcdr-empty
   (implies (and (true-listp x)
                 (natp n)
                 (<= n (len x))
                 (not (consp (nthcdr n x))))
            (equal (take n x) x))))

;; proof_to_octets of a tuple in the shape octets_to_proof builds (stated in the normal form
;; the prover reaches with nth, take and nthcdr disabled).
(local
 (defthm proof-to-octets-of-parse
   (implies (and (true-listp pts)
                 (equal (len pts) 3)
                 (true-listp resp)
                 (natp u)
                 (equal (len resp) (+ 3 u))
                 (valid-proof-tuple (list (nth 0 pts) (nth 1 pts) (nth 2 pts)
                                          (nth 0 resp) (nth 1 resp) (nth 2 resp)
                                          (take u (cdddr resp))
                                          n cs sh c)))
            (equal (proof-to-octets (list (nth 0 pts) (nth 1 pts) (nth 2 pts)
                                          (nth 0 resp) (nth 1 resp) (nth 2 resp)
                                          (take u (cdddr resp))
                                          n cs sh c))
                   (append (i2osp n 8)
                           (serialize (typed :g1 pts))
                           (serialize (typed :scalar resp))
                           (serialize (typed :g1 cs))
                           (serialize (typed :scalar sh))
                           (i2osp c *s-len*))))
   :hints (("Goal" :use ((:instance list*-of-3-nths-and-rest (x resp)))
            :in-theory (disable proof-to-octets valid-proof-tuple typed serialize
                                typed-of-cons)))))

(local
 (defthm true-listp-when-octets
   (implies (acl2::unsigned-byte-listp 8 x)
            (true-listp x))))

(local
 (defthm true-list-fix-when-true-listp
   (implies (true-listp x)
            (equal (true-list-fix x) x))))

;; The decoded proof is valid (the last check of octets_to_proof).
(defthm cd5-decode-valid
  (implies (not (equal (octets-to-proof s) :invalid))
           (valid-proof-tuple (octets-to-proof s)))
  :hints (("Goal" :in-theory (disable valid-proof-tuple read-points read-scalars))))

;; proof_to_octets inverts octets_to_proof on accepted octet strings: every octet of an
;; accepted string belongs to the encoding of its parse.
(defthm cd5-encode-decode
  (implies (and (acl2::unsigned-byte-listp 8 s)
                (not (equal (octets-to-proof s) :invalid)))
           (equal (proof-to-octets (octets-to-proof s))
                  s))
  :hints (("Goal" :in-theory (disable typed serialize typed-of-cons valid-proof-tuple
                                      read-points read-scalars proof-to-octets
                                      proof-to-octets-alt nth take nthcdr))))

;; ---------------------------------------------------------------------------------------------
;; Corollaries: unique parse, the decoder's length, trailing and missing octets

(defthm unsigned-byte-listp-of-proof-to-octets
  (implies (valid-proof-tuple p)
           (acl2::unsigned-byte-listp 8 (proof-to-octets p))))

;; The count N of the parse is the 8-octet prefix of the input.
(defthm cd5-decode-count
  (implies (not (equal (octets-to-proof s) :invalid))
           (equal (nth 7 (octets-to-proof s))
                  (os2ip (take 8 s))))
  :hints (("Goal" :in-theory (disable valid-proof-tuple read-points read-scalars))))

;; An accepted string has the length of the formula, with the N and U of its parse.
(defthm cd5-decode-length
  (implies (and (acl2::unsigned-byte-listp 8 s)
                (not (equal (octets-to-proof s) :invalid)))
           (equal (len s)
                  (+ 8
                     (* 3 *p-len*)
                     (* (+ 4 (len (nth 6 (octets-to-proof s)))) *s-len*)
                     (* (nth 7 (octets-to-proof s)) (+ *p-len* *s-len*)))))
  :hints (("Goal" :use ((:instance cd5-length (p (octets-to-proof s)))
                        cd5-encode-decode cd5-decode-valid)
           :in-theory (disable cd5-length cd5-encode-decode cd5-decode-valid
                               octets-to-proof proof-to-octets valid-proof-tuple))))

;; The parse is unique: proof_to_octets is injective on valid proof tuples, and
;; octets_to_proof is injective on accepted octet strings.
(defthm cd5-encode-injective
  (implies (and (valid-proof-tuple p)
                (valid-proof-tuple q)
                (equal (proof-to-octets p) (proof-to-octets q)))
           (equal p q))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd5-decode-encode (p p))
                        (:instance cd5-decode-encode (p q)))
           :in-theory (theory 'minimal-theory))))

(defthm cd5-decode-injective
  (implies (and (acl2::unsigned-byte-listp 8 s1)
                (acl2::unsigned-byte-listp 8 s2)
                (not (equal (octets-to-proof s1) :invalid))
                (equal (octets-to-proof s1) (octets-to-proof s2)))
           (equal s1 s2))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd5-encode-decode (s s1))
                        (:instance cd5-encode-decode (s s2)))
           :in-theory (theory 'minimal-theory))))

(local
 (defthm not-equal-append-self
   (implies (consp y)
            (not (equal x (append x y))))
   :hints (("Goal" :use ((:instance len (x (append x y))))
            :in-theory (disable len)))))

(local
 (defthm not-equal-take-self
   (implies (and (natp k)
                 (< k (len x)))
            (not (equal x (take k x))))))

(local
 (defthm octets-of-take
   (implies (and (acl2::unsigned-byte-listp 8 x)
                 (natp k)
                 (<= k (len x)))
            (acl2::unsigned-byte-listp 8 (take k x)))
   :hints (("Goal" :in-theory (disable acl2::unsigned-byte-listp-of-take take)
            :use ((:instance acl2::unsigned-byte-listp-of-take (width 8) (n k)))))))

(local
 (defthm valid-proof-tuple-not-invalid
   (implies (valid-proof-tuple p)
            (not (equal p :invalid)))))

(local
 (defthm octets-of-append
   (implies (and (acl2::unsigned-byte-listp 8 x)
                 (acl2::unsigned-byte-listp 8 y))
            (acl2::unsigned-byte-listp 8 (append x y)))))

;; Trailing octets: appending a nonempty octet string to an encoding never yields the same
;; proof.
(defthm cd5-trailing-octets-not-same-proof
  (implies (and (valid-proof-tuple p)
                (acl2::unsigned-byte-listp 8 extra)
                (consp extra))
           (not (equal (octets-to-proof (append (proof-to-octets p) extra))
                       p)))
  :hints (("Goal" :use ((:instance cd5-encode-decode
                                   (s (append (proof-to-octets p) extra))))
           :in-theory (union-theories '(not-equal-append-self valid-proof-tuple-not-invalid
                                        octets-of-append unsigned-byte-listp-of-proof-to-octets)
                                      (theory 'minimal-theory)))))

;; Missing octets: a proper prefix of an encoding never decodes to the same proof.
(defthm cd5-missing-octets-not-same-proof
  (implies (and (valid-proof-tuple p)
                (natp k)
                (< k (len (proof-to-octets p))))
           (not (equal (octets-to-proof (take k (proof-to-octets p)))
                       p)))
  :hints (("Goal" :use ((:instance cd5-encode-decode
                                   (s (take k (proof-to-octets p)))))
           :in-theory (union-theories '(not-equal-take-self valid-proof-tuple-not-invalid
                                        octets-of-take unsigned-byte-listp-of-proof-to-octets
                                        acl2::natp-compound-recognizer)
                                      (theory 'minimal-theory)))))

(local
 (defthm accepted-length-mod
   (implies (and (acl2::unsigned-byte-listp 8 s)
                 (not (equal (octets-to-proof s) :invalid)))
            (equal (len s)
                   (+ 280 (* 80 (os2ip (take 8 s)))
                      (* 32 (len (nth 6 (octets-to-proof s)))))))
   :rule-classes nil
   :hints (("Goal" :use (cd5-decode-length cd5-decode-count)
            :in-theory (disable cd5-decode-length cd5-decode-count octets-to-proof)))))

(local
 (defthm mod-32-of-difference
   (implies (and (integerp a) (integerp b) (integerp n)
                 (equal (+ (* 80 n) (* 32 a) x) (+ (* 80 n) (* 32 b))))
            (equal (mod x 32) 0))
   :rule-classes nil
   :hints (("Goal" :cases ((equal x (* 32 (- b a))))))))

(local
 (defthm take-of-take-le
   (implies (and (natp a) (natp b) (<= a b))
            (equal (take a (take b x))
                   (take a x)))))

(local
 (defthm take-8-of-append
   (implies (<= 8 (len x))
            (equal (take 8 (append x y))
                   (take 8 x)))))

(local
 (defthm accepted-minimum-length
   (implies (not (equal (octets-to-proof s) :invalid))
            (<= 280 (len s)))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable valid-proof-tuple read-points read-scalars)))))

;; Appending a number of octets that is not a multiple of S is rejected.
(defthm cd5-trailing-octets-rejected
  (implies (and (valid-proof-tuple p)
                (acl2::unsigned-byte-listp 8 extra)
                (not (equal (mod (len extra) *s-len*) 0)))
           (equal (octets-to-proof (append (proof-to-octets p) extra))
                  :invalid))
  :hints (("Goal"
           :use ((:instance accepted-length-mod (s (append (proof-to-octets p) extra)))
                 (:instance accepted-length-mod (s (proof-to-octets p)))
                 (:instance mod-32-of-difference
                            (n (os2ip (take 8 (proof-to-octets p))))
                            (a (len (nth 6 (octets-to-proof (proof-to-octets p)))))
                            (b (len (nth 6 (octets-to-proof
                                            (append (proof-to-octets p) extra)))))
                            (x (len extra))))
           :in-theory (union-theories '(take-8-of-append acl2::len-of-append
                                        natp-of-os2ip (:type-prescription len)
                                        cd5-decode-encode valid-proof-tuple-not-invalid
                                        octets-of-append
                                        unsigned-byte-listp-of-proof-to-octets)
                                      (theory 'minimal-theory)))))

;; Removing a number of trailing octets that is not a multiple of S is rejected.
(defthm cd5-missing-octets-rejected
  (implies (and (valid-proof-tuple p)
                (natp k)
                (< k (len (proof-to-octets p)))
                (not (equal (mod (- (len (proof-to-octets p)) k) *s-len*) 0)))
           (equal (octets-to-proof (take k (proof-to-octets p)))
                  :invalid))
  :hints (("Goal"
           :use ((:instance accepted-minimum-length (s (take k (proof-to-octets p))))
                 (:instance accepted-length-mod (s (take k (proof-to-octets p))))
                 (:instance accepted-length-mod (s (proof-to-octets p)))
                 (:instance mod-32-of-difference
                            (n (os2ip (take 8 (proof-to-octets p))))
                            (a (len (nth 6 (octets-to-proof (take k (proof-to-octets p))))))
                            (b (len (nth 6 (octets-to-proof (proof-to-octets p)))))
                            (x (- (len (proof-to-octets p)) k))))
           :in-theory (union-theories '(take-of-take-le acl2::len-of-take nfix
                                        (:executable-counterpart natp)
                                        natp-of-os2ip (:type-prescription len)
                                        acl2::natp-compound-recognizer
                                        cd5-decode-encode valid-proof-tuple-not-invalid
                                        octets-of-take
                                        unsigned-byte-listp-of-proof-to-octets)
                                      (theory 'minimal-theory)))))

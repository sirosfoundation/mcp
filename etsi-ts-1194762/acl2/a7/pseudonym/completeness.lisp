; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; PM-2 and PM-3: acceptance characterization and completeness of the pseudonym plugin
; "pseudonym/1" (Annex A clauses A.7.4.6 and A.7.4.7; model.lisp); RP-2 and RP-3 analogue.
;
; Statements:
;  - PM-2 (pm-2-verify-accepts): PseudonymVerify accepts a proof iff PseudonymCheckRequest
;    returns VALID, view.commitments has length k, strict parsing succeeds, commitment_generators
;    succeeds, and pseudonym_challenge on the recomputed (T1, T2) equals c; when accepted it
;    returns nym_oct = point_to_octets_E1(nym).
;  - PM-3 (pm-3-completeness): for every honest CommittedInput whose k committed messages have
;    canonical nonzero seeds m_i, canonical openings s_i and commitments D_i = Y_0 * m_i +
;    Y_1 * s_i, and for every randomness stream rng: whenever PseudonymProve returns a proof
;    (i.e. valid setup, verifier_input = verifier_id, nym != Identity_G1, and challenge does
;    not abort), the proof has length 84 + 64k and PseudonymVerify on view(input) (with own_id
;    = NONE or own_id = verifier_id) returns point_to_octets_E1(nym) = pseudonym_for(m, params).

(in-package "ETSI-CD")

(include-book "encoding")
(include-book "../../curve/algebra")
(include-book "../../cd3/binding")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

(local (in-theory (disable mm-core-sign-a mm-commitment-generators (:e mm-commitment-generators) (:e mm-create-generators))))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

;; D_i = Y_0 * m_i + Y_1 * s_i for each i.
(defun pm-commitments-match-p (ds ms ss y0 y1)
  (if (endp ds)
      (and (endp ms) (endp ss))
    (and (consp ms)
         (consp ss)
         (equal (car ds) (mm-g1-add (mm-g1-mul y0 (car ms)) (mm-g1-mul y1 (car ss))))
         (pm-commitments-match-p (cdr ds) (cdr ms) (cdr ss) y0 y1))))

;; Honest CommittedMessages: canonical nonzero m_i, canonical s_i, D_i = Y_0 * m_i + Y_1 * s_i.
(defun pm-honest-cms-p (cms y0 y1)
  (if (endp cms)
      t
    (let ((m-i (a7-cm-value (car cms)))
          (s-i (a7-cm-opening (car cms)))
          (d-i (a7-cm-commitment (car cms))))
      (and (mm-canonical-scalar m-i)
           (not (equal m-i 0))
           (mm-canonical-scalar s-i)
           (equal d-i (mm-g1-add (mm-g1-mul y0 m-i) (mm-g1-mul y1 s-i)))
           (pm-honest-cms-p (cdr cms) y0 y1)))))

;; ---------------------------------------------------------------------------------------------
;; Algebraic recomputation identities

;; Single commitment: Y0*(a + c*m) + Y1*(b + c*s) - (Y0*m + Y1*s)*c = Y0*a + Y1*b.
(defthm-m-lincomb pm-t1-single-id
  :instance g1
  :hyps ((mm-g1p y0) (mm-g1p y1)
         (integerp a) (integerp b) (integerp m) (integerp s) (integerp c))
  :given (((mm-g1-identity) (mm-g1-identity) 0))
  :concl ((mm-g1-sub (mm-g1-add (mm-g1-mul y0 (+ a (* c m)))
                                (mm-g1-mul y1 (+ b (* c s))))
                     (mm-g1-mul (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)) c))
          (mm-g1-add (mm-g1-mul y0 a) (mm-g1-mul y1 b))))

(local
 (defun pm-t1-honest-ind (ds as bs ms ss)
   (if (endp ds)
       (list as bs ms ss)
     (pm-t1-honest-ind (cdr ds) (cdr as) (cdr bs) (cdr ms) (cdr ss)))))

(local
 (defthm pm-recompute-t1-of-honest
   (implies (and (mm-g1p y0) (mm-g1p y1)
                 (integer-listp as) (integer-listp bs)
                 (integer-listp ms) (integer-listp ss)
                 (integerp c)
                 (equal (len as) (len ds))
                 (equal (len bs) (len ds))
                 (pm-commitments-match-p ds ms ss y0 y1))
            (equal (pm-recompute-t1 ds (pm-responses as c ms) (pm-responses bs c ss) c y0 y1)
                   (pm-commit-masks as bs y0 y1)))
   :hints (("Goal" :induct (pm-t1-honest-ind ds as bs ms ss))
           ("Subgoal *1/2"
            :use ((:instance pm-t1-single-id
                             (a (car as)) (b (car bs)) (m (car ms)) (s (car ss)) (c c)))))))


;; dot(ops, a + c*m mod r) = dot(ops, a) + dot(ops, m) * c.
(local
 (defun pm-dot3-ind (ops as ms)
   (if (endp ops)
       (list as ms)
     (pm-dot3-ind (cdr ops) (cdr as) (cdr ms)))))

(local
 (defthm pm-mm-dot-acc-is-g1p
   (implies (and (mm-g1p acc) (mm-in-g1 ops) (integer-listp xs) (equal (len ops) (len xs)))
            (mm-g1p (mm-dot-acc acc ops xs)))
   :hints (("Goal" :induct (mm-dot-acc acc ops xs)))))

(defthm pm-mm-dot-is-g1p
  (implies (and (mm-in-g1 ops) (integer-listp xs) (equal (len ops) (len xs)))
           (mm-g1p (mm-dot ops xs)))
  :hints (("Goal" )))

(local
 (defthm pm-dot-acc-shift
   (implies (and (mm-g1p a) (mm-g1p b) (mm-in-g1 ops) (integer-listp xs) (equal (len ops) (len xs)))
            (equal (mm-dot-acc (mm-g1-add a b) ops xs)
                   (mm-g1-add a (mm-dot-acc b ops xs))))
   :hints (("Goal" :induct (mm-dot-acc b ops xs)))))

(defthm pm-dot-cons
  (implies (and (mm-g1p p) (integerp x) (mm-in-g1 ops) (integer-listp xs) (equal (len ops) (len xs)))
           (equal (mm-dot (cons p ops) (cons x xs))
                  (mm-g1-add (mm-g1-mul p x) (mm-dot ops xs))))
  :hints (("Goal" :in-theory (enable mm-dot)
           :cases ((consp ops)))
          ("Subgoal 1"
           :use ((:instance pm-dot-acc-shift
                            (a (mm-g1-mul p x))
                            (b (mm-g1-mul (car ops) (car xs)))
                            (ops (cdr ops)) (xs (cdr xs)))))))

(local (in-theory (disable mm-dot)))

(defthm-m-lincomb pm-dot-step-lincomb
  :instance g1
  :hyps ((mm-g1p p) (mm-g1p ra) (mm-g1p rm)
         (integerp a) (integerp m) (integerp c))
  :given (((mm-g1-identity) (mm-g1-identity) 0))
  :concl ((mm-g1-add (mm-g1-mul p (+ a (* c m)))
                     (mm-g1-add ra (mm-g1-mul rm c)))
          (mm-g1-add (mm-g1-add (mm-g1-mul p a) ra)
                     (mm-g1-mul (mm-g1-add (mm-g1-mul p m) rm) c))))

(local
 (defthm pm-dot-of-responses
   (implies (and (mm-in-g1 ops)
                 (integer-listp as) (integer-listp ms)
                 (integerp c)
                 (equal (len as) (len ops))
                 (equal (len ms) (len ops)))
            (equal (mm-dot ops (pm-responses as c ms))
                   (mm-g1-add (mm-dot ops as)
                              (mm-g1-mul (mm-dot ops ms) c))))
   :hints (("Goal" :induct (pm-dot3-ind ops as ms)
            )
           ("Subgoal *1/2"
            :use ((:instance pm-dot-step-lincomb
                             (p (car ops))
                             (ra (mm-dot (cdr ops) (cdr as)))
                             (rm (mm-dot (cdr ops) (cdr ms)))
                             (a (car as)) (m (car ms)) (c c)))
            ))))

(defthm-m-lincomb pm-t2-cancel
  :instance g1
  :hyps ((mm-g1p t2) (mm-g1p nym) (integerp c))
  :given (((mm-g1-identity) (mm-g1-identity) 0))
  :concl ((mm-g1-sub (mm-g1-add t2 (mm-g1-mul nym c)) (mm-g1-mul nym c))
          t2))

(local
 (defthm pm-recompute-t2-of-honest
   (implies (and (mm-in-g1 ops)
                 (integer-listp as) (integer-listp ms)
                 (integerp c)
                 (equal (len as) (len ops))
                 (equal (len ms) (len ops)))
            (equal (pm-recompute-t2 ops (pm-responses as c ms) (mm-dot ops ms) c)
                   (mm-dot ops as)))
   :hints (("Goal" :in-theory (enable pm-recompute-t2)
            :use (pm-dot-of-responses
                  (:instance pm-t2-cancel
                             (t2 (mm-dot ops as))
                             (nym (mm-dot ops ms))
                             (c c)))))))

;; ---------------------------------------------------------------------------------------------
;; Shape helpers for pm-extract-cms, pm-responses, calculate_random_scalars, challenge

(local
 (defthm pm-extract-cms-of-honest
   (implies (and (mm-g1p y0) (mm-g1p y1)
                 (pm-honest-cms-p cms y0 y1))
            (let ((res (pm-extract-cms cms)))
              (and (not (eq res :invalid))
                   (true-listp (nth 0 res))
                   (true-listp (nth 1 res))
                   (true-listp (nth 2 res))
                   (equal (len (nth 0 res)) (len cms))
                   (equal (len (nth 1 res)) (len cms))
                   (equal (len (nth 2 res)) (len cms))
                   (pm-nonzero-scalars-p (nth 0 res))
                   (mm-valid-scalars (nth 0 res))
                   (mm-valid-scalars (nth 1 res))
                   (equal (nth 2 res) (a7-cm-commitments cms))
                   (pm-commitments-match-p (nth 2 res) (nth 0 res) (nth 1 res) y0 y1))))
   :hints (("Goal" :induct (pm-honest-cms-p cms y0 y1)))))



(local
 (defthm pm-calculate-random-scalars-shape
   (implies (natp k)
            (and (true-listp (mm-calculate-random-scalars k rng))
                 (equal (len (mm-calculate-random-scalars k rng)) k)
                 (mm-valid-scalars (mm-calculate-random-scalars k rng))))
   :hints (("Goal" :in-theory (enable mm-calculate-random-scalars mm-canonical-scalar)))))

(local
 (defthm pm-responses-shape
   (implies (and (integer-listp as) (integer-listp xs) (integerp c)
                 (equal (len as) (len xs)))
            (and (true-listp (pm-responses as c xs))
                 (equal (len (pm-responses as c xs)) (len as))
                 (mm-valid-scalars (pm-responses as c xs))))
   :hints (("Goal" :induct (pm-responses as c xs)
            :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm pm-challenge-canonical
   (implies (not (mm-failp (pm-challenge ec name params ds nym t1 t2)))
            (and (mm-canonical-scalar (pm-challenge ec name params ds nym t1 t2))
                 (integerp (pm-challenge ec name params ds nym t1 t2))
                 (<= 0 (pm-challenge ec name params ds nym t1 t2))
                 (< (pm-challenge ec name params ds nym t1 t2) *mm-r*)))
   :hints (("Goal" :in-theory (e/d (pm-challenge mm-canonical-scalar) (pm-challenge-input mm-hash-to-scalar))))))

(local
 (defthm pm-commitment-generators-g1p
   (implies (not (mm-failp (mm-commitment-generators api-id)))
            (and (mm-g1p (nth 0 (mm-commitment-generators api-id)))
                 (mm-g1p (nth 1 (mm-commitment-generators api-id)))))
   :hints (("Goal" :use (:instance cd3-commitment-generators-facts (api-id api-id))
            :in-theory (disable mm-commitment-generators)))))

;; ---------------------------------------------------------------------------------------------
;; PM-2: Acceptance characterization of PseudonymVerify

(defthm pm-2-verify-accepts
  (implies (not (mm-failp (pm-verify ec view params proof own-id)))
           (let* ((setup (pm-pseudonym-setup (a7-cv-attribute view) params))
                  (k (nth 2 setup))
                  (ops (nth 3 setup))
                  (ds (a7-cv-commitments view))
                  (parsed (pm-parse-proof proof k))
                  (nym-oct (nth 0 parsed))
                  (nym (nth 1 parsed))
                  (c (nth 2 parsed))
                  (zm (nth 3 parsed))
                  (zs (nth 4 parsed))
                  (cg (mm-commitment-generators *mm-api-id*))
                  (y0 (nth 0 cg))
                  (y1 (nth 1 cg))
                  (t1 (pm-recompute-t1 ds zm zs c y0 y1))
                  (t2 (pm-recompute-t2 ops zm nym c)))
             (and (eq (pm-check-request (a7-cv-attribute view) params own-id) :valid)
                  (not (eq setup :invalid))
                  (equal (len ds) k)
                  (not (eq parsed :invalid))
                  (not (mm-failp cg))
                  (equal (pm-challenge ec (a7-attr-name (a7-cv-attribute view))
                                       params ds nym t1 t2)
                         c)
                  (equal (pm-verify ec view params proof own-id) nym-oct))))
  :hints (("Goal" :in-theory (e/d (pm-verify)
                                       (pm-check-request pm-pseudonym-setup pm-parse-proof
                                                         pm-recompute-t1 pm-recompute-t2
                                                         pm-challenge mm-commitment-generators)))))

;; ---------------------------------------------------------------------------------------------

;; PM-3: Completeness of PseudonymProve / PseudonymVerify

(local
 (defthm pm-3-abstract
   (let* ((nym (mm-dot ops ms))
          (t1 (pm-commit-masks as bs y0 y1))
          (t2 (mm-dot ops as))
          (zm (pm-responses as c ms))
          (zs (pm-responses bs c ss))
          (proof (pm-proof-to-octets nym c zm zs)))
     (implies (and (natp k)
                   (mm-g1p y0) (mm-g1p y1)
                   (mm-in-g1 ops) (equal (len ops) k)
                   (true-listp ms) (mm-valid-scalars ms) (equal (len ms) k)
                   (true-listp ss) (mm-valid-scalars ss) (equal (len ss) k)
                   (true-listp ds) (equal (len ds) k)
                   (pm-commitments-match-p ds ms ss y0 y1)
                   (true-listp as) (mm-valid-scalars as) (equal (len as) k)
                   (true-listp bs) (mm-valid-scalars bs) (equal (len bs) k)
                   (not (equal nym (mm-g1-identity)))
                   (mm-canonical-scalar c))
              (and (equal (len proof) (pm-proof-length k))
                   (equal (pm-parse-proof proof k)
                          (list (mm-point-to-octets-e1 nym) nym c zm zs))
                   (equal (pm-recompute-t1 ds zm zs c y0 y1) t1)
                   (equal (pm-recompute-t2 ops zm nym c) t2))))
   :hints (("Goal"
            :use ((:instance pm-6-proof-length
                             (k k) (nym (mm-dot ops ms)) (c c)
                             (zm (pm-responses as c ms)) (zs (pm-responses bs c ss)))
                  (:instance pm-6-parse-encode
                             (k k) (nym (mm-dot ops ms)) (c c)
                             (zm (pm-responses as c ms)) (zs (pm-responses bs c ss)))
                  (:instance pm-recompute-t1-of-honest (c c))
                  (:instance pm-recompute-t2-of-honest (c c)))
            :in-theory (disable pm-6-proof-length pm-6-parse-encode
                                pm-recompute-t1-of-honest pm-recompute-t2-of-honest
                                pm-proof-to-octets pm-parse-proof
                                pm-commit-masks pm-recompute-t1 pm-recompute-t2
                                pm-responses pm-commitments-match-p)))))

(defthm pm-3-completeness
  (let* ((cg (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 cg))
         (y1 (nth 1 cg))
         (proof (pm-prove ec input params verifier-id rng)))
    (implies (and (not (mm-failp cg))
                  (pm-honest-cms-p (a7-ci-messages input) y0 y1)
                  (not (mm-failp proof))
                  (or (eq own-id :none) (equal own-id verifier-id)))
             (let* ((setup (pm-pseudonym-setup (a7-ci-attribute input) params))
                    (k (nth 2 setup))
                    (ms (nth 0 (pm-extract-cms (a7-ci-messages input)))))
               (and (equal (len proof) (pm-proof-length k))
                    (equal (pm-verify ec (a7-view input) params proof own-id)
                           (pm-pseudonym-for ms params))))))
  :hints (("Goal"
           :use ((:instance pm-commitment-generators-g1p (api-id *mm-api-id*))
                 (:instance pm-1-setup-shape (attribute (a7-ci-attribute input)) (params params))
                 (:instance pm-extract-cms-of-honest
                            (cms (a7-ci-messages input))
                            (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                            (y1 (nth 1 (mm-commitment-generators *mm-api-id*))))
                 (:instance pm-3-abstract
                            (k (nth 2 (pm-pseudonym-setup (a7-ci-attribute input) params)))
                            (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                            (y1 (nth 1 (mm-commitment-generators *mm-api-id*)))
                            (ops (nth 3 (pm-pseudonym-setup (a7-ci-attribute input) params)))
                            (ms (nth 0 (pm-extract-cms (a7-ci-messages input))))
                            (ss (nth 1 (pm-extract-cms (a7-ci-messages input))))
                            (ds (nth 2 (pm-extract-cms (a7-ci-messages input))))
                            (as (mm-calculate-random-scalars
                                 (nth 2 (pm-pseudonym-setup (a7-ci-attribute input) params)) rng))
                            (bs (mm-calculate-random-scalars
                                 (nth 2 (pm-pseudonym-setup (a7-ci-attribute input) params))
                                 (nthcdr (nth 2 (pm-pseudonym-setup (a7-ci-attribute input) params)) rng)))
                            (c (pm-challenge
                                ec (a7-attr-name (a7-ci-attribute input)) params
                                (nth 2 (pm-extract-cms (a7-ci-messages input)))
                                (mm-dot (nth 3 (pm-pseudonym-setup (a7-ci-attribute input) params))
                                        (nth 0 (pm-extract-cms (a7-ci-messages input))))
                                (pm-commit-masks
                                 (mm-calculate-random-scalars
                                  (nth 2 (pm-pseudonym-setup (a7-ci-attribute input) params)) rng)
                                 (mm-calculate-random-scalars
                                  (nth 2 (pm-pseudonym-setup (a7-ci-attribute input) params))
                                  (nthcdr (nth 2 (pm-pseudonym-setup (a7-ci-attribute input) params)) rng))
                                 (nth 0 (mm-commitment-generators *mm-api-id*))
                                 (nth 1 (mm-commitment-generators *mm-api-id*)))
                                (mm-dot (nth 3 (pm-pseudonym-setup (a7-ci-attribute input) params))
                                        (mm-calculate-random-scalars
                                         (nth 2 (pm-pseudonym-setup (a7-ci-attribute input) params)) rng))))))
           :in-theory (e/d (pm-prove pm-verify pm-check-request pm-pseudonym-for
                                     a7-view a7-cv-attribute a7-cv-commitments)
                           (pm-3-abstract pm-1-setup-shape pm-extract-cms-of-honest
                                          pm-commitment-generators-g1p
                                          pm-honest-cms-p pm-pseudonym-setup pm-pseudonym-bases
                                          pm-decode-params pm-extract-cms pm-parse-proof
                                          pm-proof-to-octets pm-challenge
                                          pm-commit-masks pm-recompute-t1
                                          pm-recompute-t2 pm-responses
                                          mm-commitment-generators
                                          mm-calculate-random-scalars)))))

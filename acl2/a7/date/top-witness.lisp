; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; DR-TOP, non-vacuity, part 1: the range pair of DR-TOP's hypothesis
; a3b-transcript-pairs-p from the honest range prover at two challenges, on the statement
; that DateRangeVerify computes from a date_range_setup result (lo, hi) and a commitment D.
;
; Theorems:
;  dr-top-witness-range: for naturals lo < hi < r with hi - lo < 2^32, 0 <= v <= hi - lo, an
;      integer s, randomness RNG and canonical challenges c != c', if the generators succeed,
;      the honest proofs RP1 = rp-honest-proof(n, v, s, RNG, c) and RP2 (the same at c') satisfy
;      the range conjuncts of a3b-transcript-pairs-p for D = Y0 v + Y1 s + Y0 lo (C' = D - Y0 lo,
;      n = hi - lo): RP-4's hypotheses; and D = Y0 (lo + v) + Y1 (s mod r), the form of a
;      commitment to the date lo + v;
;  dr-top-witness-range-setup: the same for (lo, hi) = date_range_setup(attr, params) whenever
;      date_range_setup accepts (dt-setup-range gives the bounds);
;  dr-top-witness-range-k2, dr-top-witness-range-k1: the instances n = 2, v = 1 (k = 2 digits,
;      digits (1 0)) and n = 1 (k = 1).

(in-package "ETSI-CD")

(include-book "top")
(include-book "../range/honest")

;; RP-4's witness with C' named.
(local
 (defthm dt-rp-4-witness-at
   (let* ((gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (bs (rp-range-bases n))
          (k (len bs))
          (proof1 (rp-honest-proof n v s rng c))
          (proof2 (rp-honest-proof n v s rng c2))
          (p1 (rp-parse-proof proof1 k))
          (p2 (rp-parse-proof proof2 k)))
     (implies (and (equal (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)) cp)
                   (integerp n) (<= 1 n) (< n (expt 2 32))
                   (integerp v) (<= 0 v) (<= v n)
                   (integerp s)
                   (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2))
                   (not (mm-failp gens)))
              (and (rp-checks-but-challenge cp n proof1)
                   (rp-checks-but-challenge cp n proof2)
                   (equal (nth 1 p1) (nth 1 p2))
                   (equal (rp-recompute-a (nth 1 p1) (nth 2 p1) (nth 0 p1) y0 y1)
                          (rp-recompute-a (nth 1 p2) (nth 2 p2) (nth 0 p2) y0 y1))
                   (equal (rp-recompute-b (nth 1 p1) (nth 2 p1) (nth 0 p1) y1)
                          (rp-recompute-b (nth 1 p2) (nth 2 p2) (nth 0 p2) y1))
                   (not (equal (nth 0 p1) (nth 0 p2))))))
   :rule-classes nil
   :hints (("Goal" :use rp-4-witness :in-theory (theory 'minimal-theory)))))

(defthm dr-top-witness-range
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (n (- hi lo))
         (bs (rp-range-bases n))
         (d (mm-g1-add (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)) (mm-g1-mul y0 lo)))
         (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
         (rp1 (rp-honest-proof n v s rng c))
         (rp2 (rp-honest-proof n v s rng c2))
         (t1 (rp-parse-proof rp1 (len bs)))
         (t2 (rp-parse-proof rp2 (len bs))))
    (implies (and (natp lo) (integerp hi) (< lo hi) (< hi *mm-r*) (< (- hi lo) (expt 2 32))
                  (integerp v) (<= 0 v) (<= v (- hi lo))
                  (integerp s)
                  (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2))
                  (not (mm-failp gens)))
             (and (rp-checks-but-challenge c-prime n rp1)
                  (rp-checks-but-challenge c-prime n rp2)
                  (equal (nth 1 t1) (nth 1 t2))
                  (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                         (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                  (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                         (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                  (not (equal (nth 0 t1) (nth 0 t2)))
                  (equal d (mm-g1-add (mm-g1-mul y0 (+ lo v)) (mm-g1-mul y1 (mod s *mm-r*)))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rp-4-no-wrap-witness (n (- hi lo)))
                 (:instance dt-rp-4-witness-at (n (- hi lo))
                            (cp (mm-g1-sub (mm-g1-add (mm-g1-add
                                                       (mm-g1-mul (nth 0 (mm-commitment-generators
                                                                          *mm-api-id*))
                                                                  v)
                                                       (mm-g1-mul (nth 1 (mm-commitment-generators
                                                                          *mm-api-id*))
                                                                  s))
                                                      (mm-g1-mul (nth 0 (mm-commitment-generators
                                                                         *mm-api-id*))
                                                                 lo))
                                           (mm-g1-mul (nth 0 (mm-commitment-generators
                                                              *mm-api-id*))
                                                      lo)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(natp (:e expt) (:e <)
                                        fix unicity-of-0 commutativity-of-+)))))

;; The same for the bounds of an accepted date_range_setup.
(defthm dr-top-witness-range-setup
  (let* ((setup (dr-date-range-setup attr params))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (n (- hi lo))
         (bs (rp-range-bases n))
         (d (mm-g1-add (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)) (mm-g1-mul y0 lo)))
         (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
         (rp1 (rp-honest-proof n v s rng c))
         (rp2 (rp-honest-proof n v s rng c2))
         (t1 (rp-parse-proof rp1 (len bs)))
         (t2 (rp-parse-proof rp2 (len bs))))
    (implies (and (not (equal setup :invalid))
                  (integerp v) (<= 0 v) (<= v (- hi lo))
                  (integerp s)
                  (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2))
                  (not (mm-failp gens)))
             (and (rp-checks-but-challenge c-prime n rp1)
                  (rp-checks-but-challenge c-prime n rp2)
                  (equal (nth 1 t1) (nth 1 t2))
                  (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                         (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                  (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                         (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                  (not (equal (nth 0 t1) (nth 0 t2)))
                  (equal d (mm-g1-add (mm-g1-mul y0 (+ lo v)) (mm-g1-mul y1 (mod s *mm-r*)))))))
  :rule-classes nil
  :hints (("Goal"
           :use (dt-setup-range
                 (:instance dr-top-witness-range
                            (lo (nth 0 (dr-date-range-setup attr params)))
                            (hi (nth 1 (dr-date-range-setup attr params)))))
           :in-theory (union-theories (theory 'minimal-theory) '(natp (:e expt) (:e <))))))

;; k = 2 digits (n = 2, v = 1: digits (1 0)) and k = 1 (n = 1).
(defthm dr-top-witness-range-k2
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (hi (+ lo 2))
         (bs (rp-range-bases 2))
         (d (mm-g1-add (mm-g1-add (mm-g1-mul y0 1) (mm-g1-mul y1 s)) (mm-g1-mul y0 lo)))
         (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
         (rp1 (rp-honest-proof 2 1 s rng c))
         (rp2 (rp-honest-proof 2 1 s rng c2))
         (t1 (rp-parse-proof rp1 (len bs)))
         (t2 (rp-parse-proof rp2 (len bs))))
    (implies (and (natp lo) (< hi *mm-r*)
                  (integerp s)
                  (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2))
                  (not (mm-failp gens)))
             (and (equal (len bs) 2)
                  (equal (rp-range-digits 1 2) '(1 0))
                  (rp-checks-but-challenge c-prime (- hi lo) rp1)
                  (rp-checks-but-challenge c-prime (- hi lo) rp2)
                  (equal (nth 1 t1) (nth 1 t2))
                  (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                         (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                  (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                         (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                  (not (equal (nth 0 t1) (nth 0 t2)))
                  (equal d (mm-g1-add (mm-g1-mul y0 (+ lo 1)) (mm-g1-mul y1 (mod s *mm-r*)))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance dr-top-witness-range (hi (+ lo 2)) (v 1)))
           :in-theory (disable rp-honest-proof rp-parse-proof rp-checks-but-challenge
                               rp-recompute-a rp-recompute-b mm-commitment-generators))))

(defthm dr-top-witness-range-k1
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (hi (+ lo 1))
         (bs (rp-range-bases 1))
         (d (mm-g1-add (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)) (mm-g1-mul y0 lo)))
         (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
         (rp1 (rp-honest-proof 1 v s rng c))
         (rp2 (rp-honest-proof 1 v s rng c2))
         (t1 (rp-parse-proof rp1 (len bs)))
         (t2 (rp-parse-proof rp2 (len bs))))
    (implies (and (natp lo) (< hi *mm-r*)
                  (or (equal v 0) (equal v 1))
                  (integerp s)
                  (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2))
                  (not (mm-failp gens)))
             (and (equal (len bs) 1)
                  (rp-checks-but-challenge c-prime (- hi lo) rp1)
                  (rp-checks-but-challenge c-prime (- hi lo) rp2)
                  (equal (nth 1 t1) (nth 1 t2))
                  (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                         (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                  (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                         (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                  (not (equal (nth 0 t1) (nth 0 t2)))
                  (equal d (mm-g1-add (mm-g1-mul y0 (+ lo v)) (mm-g1-mul y1 (mod s *mm-r*)))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance dr-top-witness-range (hi (+ lo 1))))
           :in-theory (disable rp-honest-proof rp-parse-proof rp-checks-but-challenge
                               rp-recompute-a rp-recompute-b mm-commitment-generators))))

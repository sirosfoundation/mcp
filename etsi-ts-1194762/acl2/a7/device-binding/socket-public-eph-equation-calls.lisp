; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-public-eph-rows")
(include-book "socket-transfer")
(include-book "socket-on-curve")
(include-book "socket-sm")

;; The actual run performs one link PA call, the ordered transfer loop, the
;; curve call and the ordered SM loop. The original source operands and
;; return values are exposed before any cross-language interpretation.
(defthm ep-public-eph-equations-checked-calls
  (let* ((pr (nth 0 inputs))
         (decoded (nth 1 inputs))
         (h-point (nth 5 inputs))
         (ch (nth 7 inputs))
         (cq (ep-fold-tom-commitments (ep-pr-t pr) bits))
         (cw (take 2 (ep-pr-link pr)))
         (ch-point (ep-commit-point h-point '(0 0))))
    (implies (equal (ep-device-equations-at-inputs inputs view bits) :valid)
             (and (not (mm-failp inputs))
                  (equal (ep-pa-verify (append cq ch-point cw) (nthcdr 2 (ep-pr-link pr))
                           (nth 2 ch) (ep-pr-link-z pr)) :valid)
                  (equal (ep-verify-transfer-entries 0 (ep-pr-entries pr) (nth 0 ch)
                           (a7-cv-commitments view) (ep-pr-t pr) (nth 2 decoded) bits
                           (nth 3 decoded) (nth 4 decoded)) :valid)
                  (equal (ep-on-curve-verify cq (ep-pr-oc-first pr) (nth 1 ch) (ep-pr-oc-z pr)) :valid)
                  (equal (ep-verify-sm-rounds (ep-pr-k pr) cw (ep-pr-sm pr)
                           (nth 3 ch) (nth 4 ch)) :valid))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
     '(ep-device-equations-at-inputs mm-failp)))))

;; The flattened index is used for both the proof row and its challenge.
;; The quotient selects the same BBS commitment and Tom limb.
(defthm ep-public-eph-transfer-call-at
  (acl2::b* ((pr (nth 0 inputs))
             (decoded (nth 1 inputs))
             (ch (nth 7 inputs))
             (reps (nth 2 decoded))
             ((list k1 k2 z s1 s2) (nth i (ep-pr-entries pr)))
             (j (floor i reps)))
    (implies (and (equal (ep-device-equations-at-inputs inputs view bits) :valid)
                  (natp i) (< i (len (ep-pr-entries pr))))
             (equal (ep-transfer-verify (nth j (a7-cv-commitments view)) (nth j (ep-pr-t pr))
                      k1 k2 (nth i (nth 0 ch)) z s1 s2 bits (nth 3 decoded) (nth 4 decoded)) :valid)))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-eph-equations-checked-calls
           (:instance ep-verified-transfer-entry-at
             (offset i) (index 0) (entries (ep-pr-entries (nth 0 inputs)))
             (challenges (nth 0 (nth 7 inputs))) (d (a7-cv-commitments view))
             (tm (ep-pr-t (nth 0 inputs))) (reps (nth 2 (nth 1 inputs)))
             (b-c (nth 3 (nth 1 inputs))) (b-f (nth 4 (nth 1 inputs)))))
           :in-theory (theory 'ground-zero))))

;; Each original SM scalar, bit and PA challenge comes from the same round.
(defthm ep-public-eph-sm-call-at
  (acl2::b* ((pr (nth 0 inputs))
             (ch (nth 7 inputs))
             (cw (take 2 (ep-pr-link pr)))
             ((list first alpha rr pa-z) (nth i (ep-pr-sm pr))))
    (implies (and (equal (ep-device-equations-at-inputs inputs view bits) :valid)
                  (natp i) (< i (len (ep-pr-sm pr))))
             (equal (ep-sm-round-verify (ep-pr-k pr) cw first alpha rr pa-z
                      (nth i (nth 3 ch)) (nth i (nth 4 ch))) :valid)))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-eph-equations-checked-calls
           (:instance ep-verified-sm-round-at
             (rounds (ep-pr-sm (nth 0 inputs)))
             (k-point (ep-pr-k (nth 0 inputs))) (c-w (take 2 (ep-pr-link (nth 0 inputs))))
             (bits (nth 3 (nth 7 inputs))) (es (nth 4 (nth 7 inputs)))))
           :in-theory (theory 'ground-zero))))

;; Materialize comparison operands rather than trusting a translated
;; verifier-success flag. All point operations here are the source operations.
(defun ep-eph-tom-comparison (left first target e)
  (list left (ep-tom-add first (ep-tom-scale target e))))

(defun ep-eph-comparison-holds (row)
  (equal (nth 0 row) (nth 1 row)))

(defun ep-eph-comparisons-hold (rows)
  (if (endp rows) t
    (and (ep-eph-comparison-holds (car rows))
         (ep-eph-comparisons-hold (cdr rows)))))

(defun ep-eph-pa-comparisons (c ann e pa-z)
  (acl2::b* (((list ct t1 t2 t3 t4 t5 t6 u1 u2 u3) ann)
             ((list z-t z-rt z-f z-rf z-e1 z-e2 z-g z-rg z-e3 v1 v2 v3) pa-z)
             ((list f1 p1 p2 f3 p3) (ep-pa-derived c)))
    (list u1
      (list (ep-eph-tom-comparison (ep-commit-t z-t z-rt) t1 ct e)
            (ep-eph-tom-comparison (ep-commit-t z-f z-rf) t2 f1 e)
            (ep-eph-tom-comparison
              (ep-tom-add (ep-tom-scale f1 z-t) (ep-tom-scale *ep-tom-ht* z-e1)) t3 p1 e)
            (ep-eph-tom-comparison
              (ep-tom-add (ep-tom-scale ct z-t) (ep-tom-scale *ep-tom-ht* z-e2)) t4 p2 e)
            (ep-eph-tom-comparison (ep-commit-t z-g z-rg) t5 f3 e)
            (ep-eph-tom-comparison
              (ep-tom-add (ep-tom-scale ct z-g) (ep-tom-scale *ep-tom-ht* z-e3)) t6 p3 e)
            (ep-eph-tom-comparison (ep-tom-scale *ep-tom-gt* v3) u3 u1 e)
            (ep-eph-tom-comparison
              (ep-tom-add (ep-tom-scale f1 v1) (ep-tom-scale *ep-tom-ht* v2)) u2 u1 e)))))

(defun ep-eph-pa-comparisons-hold (comp)
  (and (not (eq (nth 0 comp) :identity))
       (ep-eph-comparisons-hold (nth 1 comp))))

(defthm ep-eph-pa-comparisons-of-call
  (equal (eq (ep-pa-verify c ann e pa-z) :valid)
         (ep-eph-pa-comparisons-hold (ep-eph-pa-comparisons c ann e pa-z)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
     '(ep-pa-verify ep-tom-challenge-check ep-eph-pa-comparisons ep-eph-pa-comparisons-hold
       ep-eph-tom-comparison ep-eph-comparison-holds ep-eph-comparisons-hold)))))

(defun ep-eph-curve-comparisons (cq first e z)
  (acl2::b* (((list cx cy) cq)
             ((list c2 c3 c4 a1 a2 a3 a4 a5 a6) first)
             ((list z0 z1 z2 z3 z4 z5 z6 z7) z)
             (residual (ep-tom-sub (ep-tom-add (ep-tom-sub c4 c3) (ep-tom-scale cx 3))
                                   (ep-tom-scale *ep-tom-gt* *ep-p256-b*))))
    (list (ep-eph-tom-comparison (ep-commit-t z0 z1) a1 cx e)
          (ep-eph-tom-comparison (ep-commit-t z2 z3) a2 cy e)
          (ep-eph-tom-comparison
            (ep-tom-add (ep-tom-scale cx z0) (ep-tom-scale *ep-tom-ht* z4)) a3 c2 e)
          (ep-eph-tom-comparison
            (ep-tom-add (ep-tom-scale c2 z0) (ep-tom-scale *ep-tom-ht* z5)) a4 c3 e)
          (ep-eph-tom-comparison
            (ep-tom-add (ep-tom-scale cy z2) (ep-tom-scale *ep-tom-ht* z6)) a5 c4 e)
          (ep-eph-tom-comparison (ep-tom-scale *ep-tom-ht* z7) a6 residual e))))

(defthm ep-eph-curve-comparisons-of-call
  (equal (eq (ep-on-curve-verify cq first e z) :valid)
         (ep-eph-comparisons-hold (ep-eph-curve-comparisons cq first e z)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
     '(ep-on-curve-verify ep-tom-challenge-check ep-eph-curve-comparisons
       ep-eph-tom-comparison ep-eph-comparison-holds ep-eph-comparisons-hold)))))

(defun ep-eph-transfer-comparisons (d tm k1 k2 c z s1 s2 bits b-c b-f)
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens)))
    (list z c (expt 2 (+ bits b-c)) (expt 2 (+ bits b-c b-f)) (expt 2 b-c)
          (list (mm-g1-add (mm-g1-mul y0 z) (mm-g1-mul y1 s1))
                (mm-g1-add k1 (mm-g1-mul d c)))
          (list (ep-commit-t z s2) (ep-tom-add k2 (ep-tom-scale tm c))))))

(defun ep-eph-transfer-comparisons-hold (comp)
  (acl2::b* (((list z c z-low z-high c-bound bls tom) comp))
    (and (<= z-low z) (< z z-high) (< c c-bound)
         (ep-eph-comparison-holds bls) (ep-eph-comparison-holds tom))))

(defthm ep-eph-transfer-comparisons-of-call
  (implies (equal (ep-transfer-verify d tm k1 k2 c z s1 s2 bits b-c b-f) :valid)
           (and (not (mm-failp (mm-commitment-generators *mm-api-id*)))
                (ep-eph-transfer-comparisons-hold
                  (ep-eph-transfer-comparisons d tm k1 k2 c z s1 s2 bits b-c b-f))))
  :rule-classes nil
  :hints (("Goal" :use ep-transfer-verify-checks
           :in-theory (union-theories (theory 'ground-zero)
             '(ep-eph-transfer-comparisons ep-eph-transfer-comparisons-hold ep-eph-comparison-holds)))))

(defun ep-eph-sm-comparisons (k-point cw first alpha rr pa-z bit e)
  (let* ((point (ep-p256-scale k-point alpha))
         (cu (take 2 first))
         (cv (take 2 (nthcdr 2 first)))
         (opening (and (not (eq point :identity))
                       (list (ep-commit-point point rr) (if (equal bit 0) cu cv)))))
    (list alpha bit opening
          (ep-eph-pa-comparisons (append cw cv cu) (nthcdr 4 first) e pa-z))))

(defun ep-eph-sm-comparisons-hold (comp)
  (acl2::b* (((list alpha bit opening pa) comp))
    (and (not (equal alpha 0)) (< alpha *ep-p256-n*) (or (equal bit 0) (equal bit 1))
         (consp opening) (ep-eph-comparison-holds opening) (ep-eph-pa-comparisons-hold pa))))

(defthm ep-eph-sm-comparisons-of-call
  (implies (equal (ep-sm-round-verify k-point cw first alpha rr pa-z bit e) :valid)
           (ep-eph-sm-comparisons-hold (ep-eph-sm-comparisons k-point cw first alpha rr pa-z bit e)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-sm-round-verify-checks (c-w cw))
                       (:instance ep-eph-pa-comparisons-of-call
                         (c (append cw (take 2 (nthcdr 2 first)) (take 2 first)))
                         (ann (nthcdr 4 first))))
           :in-theory (union-theories (theory 'ground-zero)
             '(ep-eph-sm-comparisons ep-eph-sm-comparisons-hold ep-eph-comparison-holds)))))

(defun ep-public-eph-link-comparisons (inputs bits)
  (acl2::b* ((pr (nth 0 inputs))
             (cq (ep-fold-tom-commitments (ep-pr-t pr) bits))
             (cw (take 2 (ep-pr-link pr)))
             (ch-point (ep-commit-point (nth 5 inputs) '(0 0))))
    (ep-eph-pa-comparisons (append cq ch-point cw) (nthcdr 2 (ep-pr-link pr))
      (nth 2 (nth 7 inputs)) (ep-pr-link-z pr))))

(defun ep-public-eph-curve-comparisons (inputs bits)
  (let ((pr (nth 0 inputs)))
    (ep-eph-curve-comparisons (ep-fold-tom-commitments (ep-pr-t pr) bits)
      (ep-pr-oc-first pr) (nth 1 (nth 7 inputs)) (ep-pr-oc-z pr))))

(defun ep-public-eph-transfer-comparisons-at (inputs view bits i)
  (acl2::b* ((pr (nth 0 inputs))
             (decoded (nth 1 inputs))
             (j (floor i (nth 2 decoded)))
             ((list k1 k2 z s1 s2) (nth i (ep-pr-entries pr))))
    (ep-eph-transfer-comparisons (nth j (a7-cv-commitments view)) (nth j (ep-pr-t pr))
      k1 k2 (nth i (nth 0 (nth 7 inputs))) z s1 s2 bits (nth 3 decoded) (nth 4 decoded))))

(defun ep-public-eph-sm-comparisons-at (inputs i)
  (acl2::b* ((pr (nth 0 inputs))
             (ch (nth 7 inputs))
             ((list first alpha rr pa-z) (nth i (ep-pr-sm pr))))
    (ep-eph-sm-comparisons (ep-pr-k pr) (take 2 (ep-pr-link pr)) first alpha rr pa-z
      (nth i (nth 3 ch)) (nth i (nth 4 ch)))))

;; Results for the primitive tables at the exact prepared tuple. The lemma
;; on full public acceptance already supplies the hypothesis of each result.
(defthm ep-public-eph-link-and-curve-comparison-results
  (implies (equal (ep-device-equations-at-inputs inputs view bits) :valid)
           (and (ep-eph-pa-comparisons-hold (ep-public-eph-link-comparisons inputs bits))
                (ep-eph-comparisons-hold (ep-public-eph-curve-comparisons inputs bits))))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-public-eph-equations-checked-calls
            (:instance ep-eph-pa-comparisons-of-call
              (c (append (ep-fold-tom-commitments (ep-pr-t (nth 0 inputs)) bits)
                         (ep-commit-point (nth 5 inputs) '(0 0))
                         (take 2 (ep-pr-link (nth 0 inputs)))))
              (ann (nthcdr 2 (ep-pr-link (nth 0 inputs))))
              (e (nth 2 (nth 7 inputs))) (pa-z (ep-pr-link-z (nth 0 inputs))))
            (:instance ep-eph-curve-comparisons-of-call
              (cq (ep-fold-tom-commitments (ep-pr-t (nth 0 inputs)) bits))
              (first (ep-pr-oc-first (nth 0 inputs)))
              (e (nth 1 (nth 7 inputs))) (z (ep-pr-oc-z (nth 0 inputs)))))
           :in-theory (union-theories (theory 'ground-zero)
             '(ep-public-eph-link-comparisons ep-public-eph-curve-comparisons)))))

(defthm ep-public-eph-transfer-comparison-result-at
  (implies (and (equal (ep-device-equations-at-inputs inputs view bits) :valid)
                (natp i) (< i (len (ep-pr-entries (nth 0 inputs)))))
           (and (not (mm-failp (mm-commitment-generators *mm-api-id*)))
                (ep-eph-transfer-comparisons-hold (ep-public-eph-transfer-comparisons-at inputs view bits i))))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-public-eph-transfer-call-at
            (:instance ep-eph-transfer-comparisons-of-call
              (d (nth (floor i (nth 2 (nth 1 inputs))) (a7-cv-commitments view)))
              (tm (nth (floor i (nth 2 (nth 1 inputs))) (ep-pr-t (nth 0 inputs))))
              (k1 (nth 0 (nth i (ep-pr-entries (nth 0 inputs)))))
              (k2 (nth 1 (nth i (ep-pr-entries (nth 0 inputs)))))
              (z (nth 2 (nth i (ep-pr-entries (nth 0 inputs)))))
              (s1 (nth 3 (nth i (ep-pr-entries (nth 0 inputs)))))
              (s2 (nth 4 (nth i (ep-pr-entries (nth 0 inputs)))))
              (c (nth i (nth 0 (nth 7 inputs))))
              (b-c (nth 3 (nth 1 inputs))) (b-f (nth 4 (nth 1 inputs)))))
           :in-theory (union-theories (theory 'ground-zero)
             '(ep-public-eph-transfer-comparisons-at)))))

(defthm ep-public-eph-sm-comparison-result-at
  (implies (and (equal (ep-device-equations-at-inputs inputs view bits) :valid)
                (natp i) (< i (len (ep-pr-sm (nth 0 inputs)))))
           (ep-eph-sm-comparisons-hold (ep-public-eph-sm-comparisons-at inputs i)))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-public-eph-sm-call-at
            (:instance ep-eph-sm-comparisons-of-call
              (k-point (ep-pr-k (nth 0 inputs))) (cw (take 2 (ep-pr-link (nth 0 inputs))))
              (first (nth 0 (nth i (ep-pr-sm (nth 0 inputs)))))
              (alpha (nth 1 (nth i (ep-pr-sm (nth 0 inputs)))))
              (rr (nth 2 (nth i (ep-pr-sm (nth 0 inputs)))))
              (pa-z (nth 3 (nth i (ep-pr-sm (nth 0 inputs)))))
              (bit (nth i (nth 3 (nth 7 inputs)))) (e (nth i (nth 4 (nth 7 inputs))))))
           :in-theory (union-theories (theory 'ground-zero) '(ep-public-eph-sm-comparisons-at)))))

;; The request check supplies the numeric config and allowed width guards.
;; These belong to preparation, separately from the local comparisons.
(defthm ep-public-eph-request-guards
  (let* ((bits (ep-ecdsa-pop-check-request attr params))
         (decoded (ep-decode-params params)))
    (implies (not (eq bits :invalid))
             (and (ep-limb-bits-p bits)
                  (ep-valid-transfer-config-p bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero) '(ep-ecdsa-pop-check-request)))))

(defthm ep-public-eph-prepared-guard-fields
  (let* ((pe (nth p (a7-req-plugins request)))
         (device (ep-prepare-public-device-operands sha shake issuers request presentation p))
         (view (nth 1 device))
         (bits (nth 2 device))
         (decoded (ep-decode-params (a7-pe-params pe))))
    (implies (not (mm-failp device))
             (and (ep-limb-bits-p bits)
                  (ep-valid-transfer-config-p bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded))
                  (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-public-eph-request-guards
           (params (a7-pe-params (nth p (a7-req-plugins request))))
           (attr (a7-cv-attribute (nth p (nth 1 (ep-public-verifier-statements sha issuers request
             (a7-parse-presentation presentation issuers request))))))))
           :in-theory (union-theories (theory 'ground-zero)
             '(ep-prepare-public-device-operands mm-failp)))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Non-batched EcdsaPopVerify, A.7.2.11.1. The envelope wrapper checks the
; request and the view's commitment count before invoking this proof body.

(in-package "ETSI-CD")

(include-book "challenges")
(include-book "equations")

;; Prepare the public inputs in the verifier's order, preserving failures
;; from the named transcript encodings and hash functions.
(defun ep-device-proof-inputs (ec view params proof bits)
  (acl2::b* ((decoded (ep-decode-params params))
             ((when (eq decoded :invalid)) :invalid)
             ((unless (equal (nth 0 decoded) 1)) :invalid)
             (profile (nth 1 decoded))
             (reps (nth 2 decoded))
             (b-c (nth 3 decoded))
             (b-f (nth 4 decoded))
             (pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))
             ((when (eq pr :invalid)) :invalid)
             (msg (ep-device-message-from-proof ec view params pr))
             (h-msg (ep-device-message-representative msg))
             ((when (mm-failp h-msg)) h-msg)
             ((when (equal h-msg 0)) :invalid)
             (sig-r (mod (car (ep-pr-k pr)) *ep-p256-n*))
             ((when (equal sig-r 0)) :invalid)
             (h-point (ep-p256-scale *ep-p256-generator*
                                      (mod (* h-msg (pfield::inv sig-r *ep-p256-n*)) *ep-p256-n*)))
             (m-prime (ep-proof-binding-digest msg pr))
             ((when (mm-failp m-prime)) m-prime)
             (entry-count (* 2 (ep-limbs-per-coordinate bits) reps))
             (challenges (ep-ecdsa-pop-challenges m-prime entry-count b-c profile))
             ((when (mm-failp challenges)) challenges))
    (list pr decoded msg h-msg sig-r h-point m-prime challenges)))

(defun ep-verify-transfer-entries (i entries cs d tm reps bits b-c b-f)
  (declare (xargs :measure (acl2-count entries)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp entries)
      :valid
    (acl2::b* ((j (floor i reps))
               ((list k1 k2 z s1 s2) (car entries))
               ((unless (eq (ep-transfer-verify (nth j d) (nth j tm) k1 k2
                                               (car cs) z s1 s2 bits b-c b-f)
                            :valid))
                :invalid))
      (ep-verify-transfer-entries (1+ i) (cdr entries) (cdr cs) d tm reps bits b-c b-f))))

(defun ep-verify-sm-rounds (k-point c-w rounds bits es)
  (declare (xargs :measure (acl2-count rounds)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp rounds)
      :valid
    (acl2::b* (((list first alpha rr pa-z) (car rounds))
               ((unless (eq (ep-sm-round-verify k-point c-w first alpha rr pa-z
                                               (car bits) (car es))
                            :valid))
                :invalid))
      (ep-verify-sm-rounds k-point c-w (cdr rounds) (cdr bits) (cdr es)))))

(defun ep-device-proof-body (ec view params proof bits)
  (acl2::b* ((inputs (ep-device-proof-inputs ec view params proof bits))
             ((when (mm-failp inputs)) inputs)
             (pr (nth 0 inputs))
             (decoded (nth 1 inputs))
             (reps (nth 2 decoded))
             (b-c (nth 3 decoded))
             (b-f (nth 4 decoded))
             (h-point (nth 5 inputs))
             (challenges (nth 7 inputs))
             (cs (nth 0 challenges))
             (e-oc (nth 1 challenges))
             (e-link (nth 2 challenges))
             (bits-sm (nth 3 challenges))
             (es (nth 4 challenges))
             (c-q (ep-fold-tom-commitments (ep-pr-t pr) bits))
             (c-w (take 2 (ep-pr-link pr)))
             (c-h (ep-commit-point h-point '(0 0)))
             ((unless (eq (ep-pa-verify (append c-q c-h c-w) (nthcdr 2 (ep-pr-link pr))
                                        e-link (ep-pr-link-z pr))
                          :valid))
              :invalid)
             ((unless (eq (ep-verify-transfer-entries 0 (ep-pr-entries pr) cs
                                                     (a7-cv-commitments view) (ep-pr-t pr)
                                                     reps bits b-c b-f)
                          :valid))
              :invalid)
             ((unless (eq (ep-on-curve-verify c-q (ep-pr-oc-first pr) e-oc (ep-pr-oc-z pr)) :valid))
              :invalid))
    (ep-verify-sm-rounds (ep-pr-k pr) c-w (ep-pr-sm pr) bits-sm es)))

(local
 (in-theory (disable ep-parse-ecdsa-pop-proof ep-decode-params ep-limbs-per-coordinate
                     ep-ecdsa-pop-challenges ep-device-message-from-proof ep-proof-binding-digest
                     ep-device-message-representative ep-pr-k ep-pr-t ep-pr-link ep-pr-link-z
                     ep-pr-entries ep-pr-oc-first ep-pr-oc-z ep-pr-sm
                     ep-transfer-verify ep-pa-verify ep-on-curve-verify ep-sm-round-verify
                     ep-verify-transfer-entries ep-verify-sm-rounds pfield::inv mod)))

(defthm ep-device-proof-inputs-bound-message
  (let* ((inputs (ep-device-proof-inputs ec view params proof bits))
         (pr (nth 0 inputs))
         (decoded (nth 1 inputs))
         (msg (nth 2 inputs))
         (h-msg (nth 3 inputs))
         (sig-r (nth 4 inputs))
         (h-point (nth 5 inputs))
         (m-prime (nth 6 inputs))
         (challenges (nth 7 inputs)))
    (implies (not (mm-failp inputs))
             (and (not (eq pr :invalid))
                  (equal decoded (ep-decode-params params))
                  (equal (nth 0 decoded) 1)
                  (equal pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded)
                                                     (nth 3 decoded) (nth 4 decoded)))
                  (equal msg (ep-device-message-from-proof ec view params pr))
                  (equal h-msg (ep-device-message-representative msg))
                  (not (equal h-msg 0))
                  (equal sig-r (mod (car (ep-pr-k pr)) *ep-p256-n*))
                  (not (equal sig-r 0))
                  (equal h-point
                         (ep-p256-scale
                          *ep-p256-generator*
                          (mod (* h-msg (pfield::inv sig-r *ep-p256-n*)) *ep-p256-n*)))
                  (equal m-prime (ep-proof-binding-digest msg pr))
                  (equal challenges (ep-ecdsa-pop-challenges
                                     m-prime (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded))
                                     (nth 3 decoded) (nth 1 decoded))))))
  :rule-classes nil)

(defthm ep-device-proof-body-checks
  (let* ((inputs (ep-device-proof-inputs ec view params proof bits))
         (pr (nth 0 inputs))
         (decoded (nth 1 inputs))
         (h-point (nth 5 inputs))
         (challenges (nth 7 inputs))
         (c-q (ep-fold-tom-commitments (ep-pr-t pr) bits))
         (c-w (take 2 (ep-pr-link pr)))
         (c-h (ep-commit-point h-point '(0 0))))
    (iff (eq (ep-device-proof-body ec view params proof bits) :valid)
         (and (not (mm-failp inputs))
              (eq (ep-pa-verify (append c-q c-h c-w) (nthcdr 2 (ep-pr-link pr))
                                (nth 2 challenges) (ep-pr-link-z pr))
                  :valid)
              (eq (ep-verify-transfer-entries 0 (ep-pr-entries pr) (nth 0 challenges)
                                               (a7-cv-commitments view) (ep-pr-t pr)
                                               (nth 2 decoded) bits (nth 3 decoded) (nth 4 decoded))
                  :valid)
              (eq (ep-on-curve-verify c-q (ep-pr-oc-first pr)
                                      (nth 1 challenges) (ep-pr-oc-z pr))
                  :valid)
              (eq (ep-verify-sm-rounds (ep-pr-k pr) c-w (ep-pr-sm pr)
                                       (nth 3 challenges) (nth 4 challenges))
                  :valid))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                            '(ep-device-proof-body mm-failp)))))

(in-theory (disable ep-device-proof-inputs ep-device-proof-body
                    ep-verify-transfer-entries ep-verify-sm-rounds))

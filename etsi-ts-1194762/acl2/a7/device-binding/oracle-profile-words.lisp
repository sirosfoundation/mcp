; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "oracle-projections")
(include-book "device-proof")

(local
 (defun ep-derivation-entry-induct (count start j)
   (if (or (zp count) (zp j))
       (list count start j)
     (ep-derivation-entry-induct (1- count) (1+ start) (1- j)))))

(local
 (defthm ep-nth-transfer-challenges-from
   (implies (and (natp start) (natp j) (< j (nfix count))
                 (not (mm-failp (ep-transfer-challenges-from count start root b-c))))
            (equal (nth j (ep-transfer-challenges-from count start root b-c))
                   (ep-transfer-challenge root (+ start j) b-c)))
   :rule-classes nil
   :hints (("Goal" :induct (ep-derivation-entry-induct count start j)
                   :in-theory (disable ep-transfer-challenge))
           ("Subgoal *1/1" :expand ((ep-transfer-challenges-from count start root b-c))))))

(local
 (defthm ep-nth-pa-challenges-from
   (implies (and (natp start) (natp j) (< j (nfix count))
                 (not (mm-failp (ep-pa-challenges-from count start root))))
            (equal (nth j (ep-pa-challenges-from count start root))
                   (ep-pa-challenge root (+ start j))))
   :rule-classes nil
   :hints (("Goal" :induct (ep-derivation-entry-induct count start j)
                   :in-theory (disable ep-pa-challenge))
           ("Subgoal *1/1" :expand ((ep-pa-challenges-from count start root))))))

;; The verifier traverses the actual transfer list at the flat limb-major
;; index j. Its key is the same index, encoded as u16 in the transcript.
(defthm ep-raw-transfer-at-tuple-index
  (let* ((ch (ep-ecdsa-pop-challenges root count b-c profile))
         (address (ep-derivation-address :transfer root j)))
    (implies (and (not (mm-failp ch)) (natp j) (< j (nfix count)))
             (equal (nth j (nth 0 ch)) (ep-transfer-prefix (ep-raw-digest address) b-c))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-nth-transfer-challenges-from (start 0))
                 (:instance ep-raw-transfer-challenge (i j)))
           :in-theory (e/d (ep-ecdsa-pop-challenges)
                           (ep-transfer-challenges-from ep-pa-challenges-from ep-sm-bits
                            ep-on-curve-challenge ep-link-challenge ep-transfer-challenge
                            ep-derivation-address ep-raw-digest ep-transfer-prefix)))))

;; At round j the verifier consumes the j-th bit of the one SHAKE block.
;; In shared-bit mode PA uses that same value. In separate-PA mode it
;; reduces the full XMD word obtained at the separate round address.
(defthm ep-raw-sm-and-pa-at-tuple-round
  (let* ((ch (ep-ecdsa-pop-challenges root count b-c profile))
         (block (ep-raw-digest (ep-derivation-address :sm-bits root 0)))
         (pa-address (ep-derivation-address :pa root j))
         (bit (nth j (ep-sm-round-bits block))))
    (implies (and (not (mm-failp ch)) (natp j) (< j *ep-sm-rounds*))
             (and (equal (nth j (nth 3 ch)) bit)
                  (equal (nth j (nth 4 ch))
                         (if (equal profile *ep-profile-shared*)
                             bit
                           (ep-reduce-word (ep-raw-digest pa-address) *ep-p256-p*))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-nth-pa-challenges-from (count *ep-sm-rounds*) (start 0))
                 (:instance ep-raw-pa-challenge (i j)) ep-raw-sm-bits)
           :in-theory (e/d (ep-ecdsa-pop-challenges)
                           (ep-transfer-challenges-from ep-pa-challenges-from (:e ep-pa-challenges-from)
                            ep-sm-bits ep-on-curve-challenge ep-link-challenge ep-pa-challenge
                            ep-derivation-address ep-raw-digest ep-sm-round-bits ep-reduce-word)))))

(defthm ep-raw-fields-at-tuple-indexes
  (let ((ch (ep-ecdsa-pop-challenges root count b-c profile)))
    (implies (not (mm-failp ch))
             (and (equal (nth 1 ch)
                         (ep-reduce-word (ep-raw-digest (ep-derivation-address :on-curve root 0))
                                         *ep-p256-p*))
                  (equal (nth 2 ch)
                         (ep-reduce-word (ep-raw-digest (ep-derivation-address :link root 0))
                                         *ep-p256-p*)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-ecdsa-pop-challenges-profile (m-prime root) (entry-count count))
                 ep-raw-on-curve-challenge ep-raw-link-challenge)
           :in-theory (disable ep-ecdsa-pop-challenges ep-on-curve-challenge ep-link-challenge
                               ep-derivation-address ep-raw-digest ep-reduce-word))))

;; The tuple used by the real verifier body is the one covered by these
;; index theorems, with exactly limbs*reps entries and the parsed profile.
(defthm ep-device-proof-inputs-successful-raw-tuple
  (let* ((inputs (ep-device-proof-inputs ec view params proof bits))
         (decoded (nth 1 inputs))
         (root (nth 6 inputs))
         (ch (nth 7 inputs)))
    (implies (not (mm-failp inputs))
             (and (not (mm-failp root)) (not (mm-failp ch))
                  (equal ch (ep-ecdsa-pop-challenges root
                              (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded))
                              (nth 3 decoded) (nth 1 decoded))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                                             '(ep-device-proof-inputs mm-failp)))))

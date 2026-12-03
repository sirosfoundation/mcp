; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "logical-address")
(local (include-book "std/lists/take" :dir :system))

;; Fixed-length byte projection for the first messages in transfer-row order.
(defun ep-decode-transfer-announcement (octets)
  (list (mm-decode-g1 (ev-rd *mm-p-len* octets) t)
        (ep-tom-decompress (ev-rd *ep-compressed-point-bytes* (ev-sk *mm-p-len* octets)))))

(defun ep-decode-transfer-announcements (count octets)
  (if (zp count)
      nil
    (cons (ep-decode-transfer-announcement (ev-rd *ep-transfer-announcement-bytes* octets))
          (ep-decode-transfer-announcements (1- count)
                                            (ev-sk *ep-transfer-announcement-bytes* octets)))))

(defun ep-transfer-entry-announcements (entries)
  (if (endp entries)
      nil
    (cons (list (caar entries) (cadar entries))
          (ep-transfer-entry-announcements (cdr entries)))))

(local
 (defthm ep-read-transfer-entry-announcement-readback
   (let ((entry (mv-nth 0 (ep-read-transfer-entry octets z-bytes)))
         (announcement (mv-nth 1 (ep-read-transfer-entry octets z-bytes))))
     (implies (not (eq entry :invalid))
              (and (true-listp announcement)
                   (equal (len announcement) *ep-transfer-announcement-bytes*)
                   (equal (ep-decode-transfer-announcement announcement)
                          (list (car entry) (cadr entry))))))
   :hints (("Goal" :in-theory (e/d (ep-read-transfer-entry ep-decode-transfer-announcement a7-read
                                                           ev-rd ev-sk)
                                  (mm-decode-g1 ep-tom-decompress a7-read-uint))))))

(defthm ep-decode-transfer-announcements-of-read-transfer-entries
  (let ((entries (mv-nth 0 (ep-read-transfer-entries count octets z-bytes)))
        (announcement (mv-nth 1 (ep-read-transfer-entries count octets z-bytes))))
    (implies (not (eq entries :invalid))
             (equal (ep-decode-transfer-announcements count announcement)
                    (ep-transfer-entry-announcements entries))))
  :hints (("Goal" :induct (ep-read-transfer-entries count octets z-bytes)
           :in-theory (e/d (ep-read-transfer-entries ep-decode-transfer-announcements)
                           (ep-read-transfer-entry ep-decode-transfer-announcement)))))

;; The scalar-multiplication first messages are the unbroken 14-point blocks
;; in round order.  In each round omit alpha, the opened randomness and PA z.
(defun ep-decode-sm-announcements (count octets)
  (if (zp count)
      nil
    (cons (ep-parse-tom-points 14 (ev-rd *ep-sm-first-bytes* octets))
          (ep-decode-sm-announcements (1- count) (ev-sk *ep-sm-first-bytes* octets)))))

(defun ep-sm-round-announcements (rounds)
  (if (endp rounds)
      nil
    (cons (caar rounds) (ep-sm-round-announcements (cdr rounds)))))

(local
 (defthm ep-read-sm-round-announcement-readback
   (let ((round (mv-nth 0 (ep-read-sm-round octets)))
         (announcement (mv-nth 1 (ep-read-sm-round octets))))
     (implies (not (eq round :invalid))
              (and (true-listp announcement)
                   (equal (len announcement) *ep-sm-first-bytes*)
                   (equal (ep-parse-tom-points 14 announcement) (car round)))))
   :hints (("Goal" :in-theory (e/d (ep-read-sm-round a7-read)
                                  (ep-parse-tom-points ep-parse-scalars a7-read-uint))))))

(defthm ep-decode-sm-announcements-of-read-sm-rounds
  (let ((rounds (mv-nth 0 (ep-read-sm-rounds count octets)))
        (announcement (mv-nth 1 (ep-read-sm-rounds count octets))))
    (implies (not (eq rounds :invalid))
             (equal (ep-decode-sm-announcements count announcement)
                    (ep-sm-round-announcements rounds))))
  :hints (("Goal" :induct (ep-read-sm-rounds count octets)
           :in-theory (e/d (ep-read-sm-rounds ep-decode-sm-announcements)
                           (ep-read-sm-round ep-parse-tom-points)))))

(local
 (defthm ep-read-point-scalar-block-announcement-readback
   (let ((points (mv-nth 0 (ep-read-point-scalar-block p-count s-count octets)))
         (point-oct (mv-nth 1 (ep-read-point-scalar-block p-count s-count octets))))
     (implies (not (eq points :invalid))
              (equal (ep-parse-tom-points p-count point-oct) points)))
   :hints (("Goal" :in-theory (e/d (ep-read-point-scalar-block)
                                  (ep-parse-tom-points ep-parse-scalars a7-read))))))

;;  The raw key is sufficient to construct the parsed announcement vector
;;  without reading any response. The link block includes the two linked
;;  commitments followed by the PA first messages, as in the wire parser.
(defun ep-decode-logical-first (address limb-count reps)
  (let* ((message-data (ep-decode-logical-message (nth 0 address)))
         (t-oct (nth 5 message-data)))
    (list (ep-p256-decompress (nth 1 address))
          (ep-parse-tom-points limb-count t-oct)
          (ep-decode-transfer-announcements (* limb-count reps) (nth 2 address))
          (ep-parse-tom-points 9 (nth 3 address))
          (ep-parse-tom-points 12 (nth 4 address))
          (ep-decode-sm-announcements *ep-sm-rounds* (nth 5 address)))))

(defun ep-parsed-first (pr)
  (list (ep-pr-k pr) (ep-pr-t pr) (ep-transfer-entry-announcements (ep-pr-entries pr))
        (ep-pr-oc-first pr) (ep-pr-link pr) (ep-sm-round-announcements (ep-pr-sm pr))))

;; Separate the proof-parser replay from the scope transcript theorem.
(local
 (defthm ep-parse-proof-first-reads
   (let* ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))
          (limb-count (* 2 (ep-limbs-per-coordinate bits))))
     (implies (not (eq pr :invalid))
              (equal (ep-parsed-first pr)
                     (list (ep-p256-decompress (ep-pr-k-oct pr))
                           (ep-parse-tom-points limb-count (ep-pr-t-oct pr))
                           (ep-decode-transfer-announcements (* limb-count reps) (ep-pr-tr-ann pr))
                           (ep-parse-tom-points 9 (ep-pr-oc-first-oct pr))
                           (ep-parse-tom-points 12 (ep-pr-link-oct pr))
                           (ep-decode-sm-announcements *ep-sm-rounds* (ep-pr-sm-first-oct pr))))))
   :hints (("Goal"
            :do-not-induct t
            :in-theory (set-difference-theories
                        (union-theories
                         (theory 'ground-zero)
                         '(ep-parse-ecdsa-pop-proof ep-parsed-first
                           ep-pr-k ep-pr-t ep-pr-entries ep-pr-oc-first ep-pr-link ep-pr-sm
                           ep-pr-k-oct ep-pr-t-oct ep-pr-tr-ann ep-pr-oc-first-oct
                           ep-pr-link-oct ep-pr-sm-first-oct
                           ep-read-point-scalar-block-announcement-readback
                           ep-decode-transfer-announcements-of-read-transfer-entries
                           ep-decode-sm-announcements-of-read-sm-rounds
                           nth nth-0-cons nth-add1))
                        '(acl2::commutativity-of-* acl2::associativity-of-*))))))

(defthm ep-decode-logical-first-of-verifier-proof
  (let* ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))
         (msg (ep-device-message-from-proof ec view params pr))
         (limb-count (* 2 (ep-limbs-per-coordinate bits))))
    (implies (and (not (eq pr :invalid)) (ep-readable-scope-p ec view params pr))
             (equal (ep-decode-logical-first (ep-logical-device-address msg pr) limb-count reps)
                    (ep-parsed-first pr))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-decode-logical-message-of-verifier-message
                            (pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))))
           :in-theory (e/d (ep-decode-logical-first ep-logical-device-address ep-readable-scope-p)
                           (ep-parse-ecdsa-pop-proof ep-parsed-first ep-device-message-from-proof
                            ep-plugin-statement ep-decode-logical-message mm-failp
                            a7-ec-plugin-index a7-ec-env a7-ec-nonce a7-attr-name a7-cv-attribute
                            ep-pr-k-oct ep-pr-oc-first-oct ep-pr-t-oct ep-pr-tr-ann ep-pr-link-oct
                            ep-pr-sm-first-oct ep-pr-nh ep-limbs-per-coordinate
                            ep-decode-transfer-announcements ep-parse-tom-points
                            ep-p256-decompress ep-decode-sm-announcements)))))

(local
 (defthm ep-read-successful-word-is-true-list
   (implies (not (eq (mv-nth 0 (a7-read n octets)) :invalid))
            (true-listp (mv-nth 0 (a7-read n octets))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm ep-parse-proof-t-is-true-list
   (let ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f)))
     (implies (not (eq pr :invalid)) (true-listp (ep-pr-t-oct pr))))
   :rule-classes nil
   :hints (("Goal"
            :do-not-induct t
            :use (:instance ep-read-successful-word-is-true-list
                            (n (* 33 2 (ep-limbs-per-coordinate bits)))
                            (octets (mv-nth 1 (a7-read 33 (mv-nth 1 (a7-read 32
                                                              (mv-nth 1 (a7-read 4 proof))))))))
            :in-theory (union-theories
                        (theory 'ground-zero)
                        '(ep-parse-ecdsa-pop-proof ep-pr-t-oct mv-nth nth nth-0-cons nth-add1))))))

;; The wire proof supplies T as a complete byte string. Successful message
;; construction suffices to read it back from the logical key.
(defthm ep-decode-logical-first-of-checked-message
  (let* ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))
         (msg (ep-device-message-from-proof ec view params pr))
         (limb-count (* 2 (ep-limbs-per-coordinate bits))))
    (implies (and (not (eq pr :invalid)) (not (mm-failp msg)))
             (equal (ep-decode-logical-first (ep-logical-device-address msg pr) limb-count reps)
                    (ep-parsed-first pr))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-parse-proof-t-is-true-list
                 (:instance ep-decode-logical-message-reads-t
                            (pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))))
           :in-theory (union-theories
                       (theory 'ground-zero)
                       '(ep-decode-logical-first ep-logical-device-address ep-parse-proof-first-reads
                         ev-true-list-fix-when-true-listp nth nth-0-cons nth-add1)))))

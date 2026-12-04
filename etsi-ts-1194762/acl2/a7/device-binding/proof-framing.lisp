; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "proof-encoding")
(local (include-book "../envelope/read-framing"))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local
 (in-theory (disable a7-read a7-read-uint a7-read-u16 a7-at-end mm-octetsp mm-i2osp mm-os2ip
                     ep-proof-length ep-transfer-response-bytes ep-limbs-per-coordinate
                     ep-tom-decompress mm-decode-g1 ep-p256-decompress ep-parse-tom-points)))

(defun ep-frame-proof-scalars (scalars)
  (if (endp scalars)
      nil
    (append (mm-i2osp (car scalars) *mm-s-len*)
            (ep-frame-proof-scalars (cdr scalars)))))

(defun ep-frame-transfer-rows (entries announcements z-width)
  (if (endp entries)
      nil
    (let ((entry (car entries)))
      (append (take *ep-transfer-announcement-bytes* announcements)
              (mm-i2osp (nth 2 entry) z-width)
              (mm-i2osp (nth 3 entry) *mm-s-len*)
              (mm-i2osp (nth 4 entry) *mm-s-len*)
              (ep-frame-transfer-rows (cdr entries)
                                      (nthcdr *ep-transfer-announcement-bytes* announcements)
                                      z-width)))))

(defun ep-frame-sm-rounds (rounds announcements)
  (if (endp rounds)
      nil
    (let ((round (car rounds)))
      (append (take *ep-sm-first-bytes* announcements)
              (mm-i2osp (nth 1 round) *mm-s-len*)
              (ep-frame-proof-scalars (nth 2 round))
              (ep-frame-proof-scalars (nth 3 round))
              (ep-frame-sm-rounds (cdr rounds) (nthcdr *ep-sm-first-bytes* announcements))))))

;; Use only the decoded integers and original announcement octets. Point
;; interpretation is independent of this byte framing theorem.
(defun ep-frame-parsed-proof (pr bits b-c b-f)
  (append *ep-proof-magic*
          (ep-pr-nh pr)
          (ep-pr-k-oct pr)
          (ep-pr-t-oct pr)
          (ep-frame-transfer-rows (ep-pr-entries pr) (ep-pr-tr-ann pr)
                                  (ep-transfer-response-bytes bits b-c b-f))
          (ep-pr-oc-first-oct pr)
          (ep-frame-proof-scalars (ep-pr-oc-z pr))
          (ep-pr-link-oct pr)
          (ep-frame-proof-scalars (ep-pr-link-z pr))
          (mm-i2osp *ep-sm-rounds* 2)
          (ep-frame-sm-rounds (ep-pr-sm pr) (ep-pr-sm-first-oct pr))))

(local
 (defthm ep-parse-scalars-reframe
   (let ((scalars (ep-parse-scalars count modulus input)))
     (implies (and (mm-octetsp input) (not (eq scalars :invalid)))
              (equal (ep-frame-proof-scalars scalars) input)))
   :rule-classes nil
   :hints (("Goal" :induct (ep-parse-scalars count modulus input)
            :in-theory (enable a7-at-end mm-octetsp))
           ("Subgoal *1/5" :use (:instance a7-read-uint-framing (width *mm-s-len*))))))

(local
 (defthm ep-read-transfer-entry-reframe
   (let ((entry (mv-nth 0 (ep-read-transfer-entry input z-width)))
         (first (mv-nth 1 (ep-read-transfer-entry input z-width)))
         (rest (mv-nth 2 (ep-read-transfer-entry input z-width))))
     (implies (and (mm-octetsp input) (not (eq entry :invalid)))
              (and (equal (len first) *ep-transfer-announcement-bytes*)
                   (mm-octetsp rest)
                   (equal (append first (mm-i2osp (nth 2 entry) z-width)
                                  (mm-i2osp (nth 3 entry) *mm-s-len*)
                                  (mm-i2osp (nth 4 entry) *mm-s-len*) rest)
                          input))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance a7-read-octets-framing (width *mm-p-len*))
                  (:instance a7-read-octets-framing (width *ep-compressed-point-bytes*)
                             (input (mv-nth 1 (a7-read *mm-p-len* input))))
                  (:instance a7-read-uint-framing (width z-width)
                             (input (mv-nth 1 (a7-read *ep-compressed-point-bytes*
                                                           (mv-nth 1 (a7-read *mm-p-len* input))))))
                  (:instance a7-read-uint-framing (width *mm-s-len*)
                             (input (mv-nth 1 (a7-read-uint z-width
                                             (mv-nth 1 (a7-read *ep-compressed-point-bytes*
                                                           (mv-nth 1 (a7-read *mm-p-len* input))))))))
                  (:instance a7-read-uint-framing (width *mm-s-len*)
                             (input (mv-nth 1 (a7-read-uint *mm-s-len*
                                             (mv-nth 1 (a7-read-uint z-width
                                             (mv-nth 1 (a7-read *ep-compressed-point-bytes*
                                                           (mv-nth 1 (a7-read *mm-p-len* input)))))))))))
            :in-theory (enable ep-read-transfer-entry)))))

(local
 (defthm ep-read-transfer-entries-reframe
   (let ((entries (mv-nth 0 (ep-read-transfer-entries count input z-width)))
         (first (mv-nth 1 (ep-read-transfer-entries count input z-width)))
         (rest (mv-nth 2 (ep-read-transfer-entries count input z-width))))
     (implies (and (mm-octetsp input) (not (eq entries :invalid)))
              (and (mm-octetsp rest)
                   (equal (append (ep-frame-transfer-rows entries first z-width) rest) input))))
   :rule-classes nil
   :hints (("Goal" :induct (ep-read-transfer-entries count input z-width)
            :in-theory (disable ep-read-transfer-entry))
           ("Subgoal *1/2" :use ep-read-transfer-entry-reframe)
           ("Subgoal *1/3" :use ep-read-transfer-entry-reframe)
           ("Subgoal *1/4" :use ep-read-transfer-entry-reframe))))

(local
 (defthm ep-read-point-scalar-block-reframe
   (let ((points (mv-nth 0 (ep-read-point-scalar-block p-count s-count input)))
         (first (mv-nth 1 (ep-read-point-scalar-block p-count s-count input)))
         (scalars (mv-nth 2 (ep-read-point-scalar-block p-count s-count input)))
         (rest (mv-nth 3 (ep-read-point-scalar-block p-count s-count input))))
     (implies (and (mm-octetsp input) (not (eq points :invalid)))
              (and (mm-octetsp rest)
                   (equal (append first (ep-frame-proof-scalars scalars) rest) input))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance a7-read-octets-framing (width (* *ep-compressed-point-bytes* p-count)))
                  (:instance a7-read-octets-framing (width (* *mm-s-len* s-count))
                             (input (mv-nth 1 (a7-read (* *ep-compressed-point-bytes* p-count) input))))
                  (:instance ep-parse-scalars-reframe (count s-count) (modulus *ep-p256-p*)
                             (input (mv-nth 0 (a7-read (* *mm-s-len* s-count)
                                                    (mv-nth 1 (a7-read (* *ep-compressed-point-bytes* p-count)
                                                                      input)))))))
            :in-theory (enable ep-read-point-scalar-block)))))

(local
 (defthm ep-read-sm-round-reframe
   (let ((round (mv-nth 0 (ep-read-sm-round input)))
         (first (mv-nth 1 (ep-read-sm-round input)))
         (rest (mv-nth 2 (ep-read-sm-round input))))
     (implies (and (mm-octetsp input) (not (eq round :invalid)))
              (and (equal (len first) *ep-sm-first-bytes*)
                   (mm-octetsp rest)
                   (equal (append first (mm-i2osp (nth 1 round) *mm-s-len*)
                                  (ep-frame-proof-scalars (nth 2 round))
                                  (ep-frame-proof-scalars (nth 3 round)) rest)
                          input))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance a7-read-octets-framing (width *ep-sm-first-bytes*))
                  (:instance a7-read-uint-framing (width *mm-s-len*)
                             (input (mv-nth 1 (a7-read *ep-sm-first-bytes* input))))
                  (:instance a7-read-octets-framing (width 64)
                             (input (mv-nth 1 (a7-read-uint *mm-s-len*
                                                        (mv-nth 1 (a7-read *ep-sm-first-bytes* input))))))
                  (:instance a7-read-octets-framing (width 384)
                             (input (mv-nth 1 (a7-read 64
                                             (mv-nth 1 (a7-read-uint *mm-s-len*
                                                        (mv-nth 1 (a7-read *ep-sm-first-bytes* input))))))))
                  (:instance ep-parse-scalars-reframe (count 2) (modulus *ep-p256-p*)
                             (input (mv-nth 0 (a7-read 64
                                             (mv-nth 1 (a7-read-uint *mm-s-len*
                                                        (mv-nth 1 (a7-read *ep-sm-first-bytes* input))))))))
                  (:instance ep-parse-scalars-reframe (count 12) (modulus *ep-p256-p*)
                             (input (mv-nth 0 (a7-read 384
                                             (mv-nth 1 (a7-read 64
                                             (mv-nth 1 (a7-read-uint *mm-s-len*
                                                        (mv-nth 1 (a7-read *ep-sm-first-bytes* input)))))))))))
            :in-theory (enable ep-read-sm-round)))))

(local
 (defthm ep-read-sm-rounds-reframe
   (let ((rounds (mv-nth 0 (ep-read-sm-rounds count input)))
         (first (mv-nth 1 (ep-read-sm-rounds count input)))
         (rest (mv-nth 2 (ep-read-sm-rounds count input))))
     (implies (and (mm-octetsp input) (not (eq rounds :invalid)))
              (and (mm-octetsp rest)
                   (equal (append (ep-frame-sm-rounds rounds first) rest) input))))
   :rule-classes nil
   :hints (("Goal" :induct (ep-read-sm-rounds count input)
            :in-theory (disable ep-read-sm-round))
           ("Subgoal *1/2" :use ep-read-sm-round-reframe)
           ("Subgoal *1/3" :use ep-read-sm-round-reframe)
           ("Subgoal *1/4" :use ep-read-sm-round-reframe))))

(local
 (defun ep-proof-after-magic (proof)
   (mv-let (magic rest) (a7-read 4 proof)
     (declare (ignore magic))
     rest)))

(local
 (defun ep-proof-after-salt (proof)
   (mv-let (salt rest) (a7-read 32 (ep-proof-after-magic proof))
     (declare (ignore salt))
     rest)))

(local
 (defun ep-proof-after-nonce-point (proof)
   (mv-let (point rest) (a7-read *ep-compressed-point-bytes* (ep-proof-after-salt proof))
     (declare (ignore point))
     rest)))

(local
 (defun ep-proof-after-commitments (proof bits)
   (mv-let (commitments rest)
     (a7-read (* *ep-compressed-point-bytes* 2 (ep-limbs-per-coordinate bits))
              (ep-proof-after-nonce-point proof))
     (declare (ignore commitments))
     rest)))

(local
 (defun ep-proof-after-transfers (proof bits reps b-c b-f)
   (mv-let (entries announcements rest)
     (ep-read-transfer-entries (* (* 2 (ep-limbs-per-coordinate bits)) reps)
                               (ep-proof-after-commitments proof bits)
                               (ep-transfer-response-bytes bits b-c b-f))
     (declare (ignore entries announcements))
     rest)))

(local
 (defun ep-proof-after-on-curve (proof bits reps b-c b-f)
   (mv-let (points announcements scalars rest)
     (ep-read-point-scalar-block 9 8 (ep-proof-after-transfers proof bits reps b-c b-f))
     (declare (ignore points announcements scalars))
     rest)))

(local
 (defun ep-proof-after-link (proof bits reps b-c b-f)
   (mv-let (points announcements scalars rest)
     (ep-read-point-scalar-block 12 12 (ep-proof-after-on-curve proof bits reps b-c b-f))
     (declare (ignore points announcements scalars))
     rest)))

;; Every successfully parsed EPH proof is precisely the canonical framing of
;; that parse's data. The parser's admission checks supply the profile,
;; field sizes, scalar ranges, and end of input.
(defthm ep-parse-ecdsa-pop-proof-reframe
  (let ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f)))
    (implies (not (eq pr :invalid))
             (equal (ep-frame-parsed-proof pr bits b-c b-f) proof)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance a7-read-octets-framing (width 4) (input proof))
                 (:instance a7-read-octets-framing (width 32) (input (ep-proof-after-magic proof)))
                 (:instance a7-read-octets-framing (width *ep-compressed-point-bytes*)
                            (input (ep-proof-after-salt proof)))
                 (:instance a7-read-octets-framing
                            (width (* *ep-compressed-point-bytes* 2 (ep-limbs-per-coordinate bits)))
                            (input (ep-proof-after-nonce-point proof)))
                 (:instance ep-read-transfer-entries-reframe
                            (count (* (* 2 (ep-limbs-per-coordinate bits)) reps))
                            (input (ep-proof-after-commitments proof bits))
                            (z-width (ep-transfer-response-bytes bits b-c b-f)))
                 (:instance ep-read-point-scalar-block-reframe (p-count 9) (s-count 8)
                            (input (ep-proof-after-transfers proof bits reps b-c b-f)))
                 (:instance ep-read-point-scalar-block-reframe (p-count 12) (s-count 12)
                            (input (ep-proof-after-on-curve proof bits reps b-c b-f)))
                 (:instance a7-read-uint-framing (width 2)
                            (input (ep-proof-after-link proof bits reps b-c b-f)))
                 (:instance ep-read-sm-rounds-reframe (count *ep-sm-rounds*)
                            (input (mv-nth 1 (a7-read-u16 (ep-proof-after-link proof bits reps b-c b-f))))))
           :in-theory (e/d (ep-parse-ecdsa-pop-proof a7-read-u16 a7-at-end mm-octetsp)
                           (ep-read-transfer-entries ep-read-point-scalar-block ep-read-sm-rounds
                            associativity-of-* commutativity-of-*
                            ep-frame-proof-scalars ep-frame-transfer-rows ep-frame-sm-rounds)))))

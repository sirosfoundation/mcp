; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A.7.2.3 and A.7.2.9: point and scalar decoding, followed by the
; frozen EPH version-1 proof layout. Keep the announcement octets read
; from the wire for the challenge computation of A.7.2.8.

(in-package "ETSI-CD")

(include-book "params")
(include-book "../../mm/core")
(include-book "std/util/bstar" :dir :system)

;; NIST SP 800-186, section 3.2.1.3, and Annex A.7.2.2.
(defconst *ep-p256-n* #xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551)
(defconst *ep-tom-p* #xffffffff0000000100000000000000017e72b42b30e7317793135661b1c4b117)
(defconst *ep-tom-a* (- *ep-tom-p* 3))
(defconst *ep-tom-b* 81531206846337786915455327229510804132577517753388365729879493166393691077718)
(defconst *ep-proof-magic* (append (mm-ascii "EPH") (list 1)))
(defconst *ep-sm-rounds* 128)
(defconst *ep-compressed-point-bytes* 33)
(defconst *ep-sm-first-bytes* 462)
(defconst *ep-transfer-announcement-bytes* (+ *mm-p-len* *ep-compressed-point-bytes*))

(defun ep-tom-decompress (octets)
  (ep-curve-decompress octets *ep-tom-p* *ep-tom-a* *ep-tom-b* t))

;; The fixed-size subreaders consume one complete vector. The callers read
;; its declared byte count before invoking them.
(defun ep-parse-tom-points (count octets)
  (if (zp count)
      (if (a7-at-end octets) nil :invalid)
    (acl2::b* (((mv bytes rest) (a7-read *ep-compressed-point-bytes* octets))
               ((when (eq bytes :invalid)) :invalid)
               (point (ep-tom-decompress bytes))
               ((when (eq point :invalid)) :invalid)
               (points (ep-parse-tom-points (1- count) rest))
               ((when (eq points :invalid)) :invalid))
      (cons point points))))

(defun ep-parse-scalars (count modulus octets)
  (if (zp count)
      (if (a7-at-end octets) nil :invalid)
    (acl2::b* (((mv scalar rest) (a7-read-uint *mm-s-len* octets))
               ((when (or (eq scalar :invalid) (>= scalar modulus))) :invalid)
               (scalars (ep-parse-scalars (1- count) modulus rest))
               ((when (eq scalars :invalid)) :invalid))
      (cons scalar scalars))))

;; Parse a transfer entry and retain the original compressed announcement pair.
(defun ep-read-transfer-entry (octets z-bytes)
  (acl2::b* (((mv k1-oct rest) (a7-read *mm-p-len* octets))
             ((mv k2-oct rest) (a7-read *ep-compressed-point-bytes* rest))
             ((mv z rest) (a7-read-uint z-bytes rest))
             ((mv s1 rest) (a7-read-uint *mm-s-len* rest))
             ((mv s2 rest) (a7-read-uint *mm-s-len* rest))
             ((when (or (eq k1-oct :invalid) (eq k2-oct :invalid)
                        (eq z :invalid) (eq s1 :invalid) (eq s2 :invalid)
                        (>= s1 *mm-r*) (>= s2 *ep-p256-p*)))
              (mv :invalid nil octets))
             (k1 (mm-decode-g1 k1-oct t))
             (k2 (ep-tom-decompress k2-oct))
             ((when (or (eq k1 :invalid) (eq k2 :invalid)))
              (mv :invalid nil octets)))
    (mv (list k1 k2 z s1 s2) (append k1-oct k2-oct) rest)))

(defun ep-read-transfer-entries (count octets z-bytes)
  (if (zp count)
      (mv nil nil octets)
    (acl2::b* (((mv entry announcement rest) (ep-read-transfer-entry octets z-bytes))
               ((when (eq entry :invalid)) (mv :invalid nil octets))
               ((mv entries announcements rest) (ep-read-transfer-entries (1- count) rest z-bytes))
               ((when (eq entries :invalid)) (mv :invalid nil octets)))
      (mv (cons entry entries) (append announcement announcements) rest))))

;; The parser shares this point-and-scalar block reader between the on-curve
;; proof and the link. The returned point bytes are the ones used by Tr.
(defun ep-read-point-scalar-block (point-count scalar-count octets)
  (acl2::b* (((mv point-oct rest) (a7-read (* *ep-compressed-point-bytes* point-count) octets))
             ((mv scalar-oct rest) (a7-read (* *mm-s-len* scalar-count) rest))
             ((when (or (eq point-oct :invalid) (eq scalar-oct :invalid)))
              (mv :invalid nil nil octets))
             (points (ep-parse-tom-points point-count point-oct))
             (scalars (ep-parse-scalars scalar-count *ep-p256-p* scalar-oct))
             ((when (or (eq points :invalid) (eq scalars :invalid)))
              (mv :invalid nil nil octets)))
    (mv points point-oct scalars rest)))

(defun ep-read-sm-round (octets)
  (acl2::b* (((mv first-oct rest) (a7-read *ep-sm-first-bytes* octets))
             ((mv alpha rest) (a7-read-uint *mm-s-len* rest))
             ((mv rr-oct rest) (a7-read 64 rest))
             ((mv pa-z-oct rest) (a7-read 384 rest))
             ((when (or (eq first-oct :invalid) (eq alpha :invalid)
                        (eq rr-oct :invalid) (eq pa-z-oct :invalid) (>= alpha *ep-p256-n*)))
              (mv :invalid nil octets))
             (first (ep-parse-tom-points 14 first-oct))
             (rr (ep-parse-scalars 2 *ep-p256-p* rr-oct))
             (pa-z (ep-parse-scalars 12 *ep-p256-p* pa-z-oct))
             ((when (or (eq first :invalid) (eq rr :invalid) (eq pa-z :invalid)))
              (mv :invalid nil octets)))
    (mv (list first alpha rr pa-z) first-oct rest)))

(defun ep-read-sm-rounds (count octets)
  (if (zp count)
      (mv nil nil octets)
    (acl2::b* (((mv round first-oct rest) (ep-read-sm-round octets))
               ((when (eq round :invalid)) (mv :invalid nil octets))
               ((mv rounds first-octets rest) (ep-read-sm-rounds (1- count) rest))
               ((when (eq rounds :invalid)) (mv :invalid nil octets)))
      (mv (cons round rounds) (append first-oct first-octets) rest))))

(defun ep-transfer-response-bytes (bits b-c b-f)
  (ceiling (+ bits b-c b-f) 8))

(defun ep-proof-length (bits reps b-c b-f)
  (let ((k (ep-limbs-per-coordinate bits))
        (z-bytes (ep-transfer-response-bytes bits b-c b-f)))
    (+ 121980 (* 66 k) (* 2 k reps (+ 145 z-bytes)))))

(defun ep-parse-ecdsa-pop-proof (proof bits reps b-c b-f)
  (acl2::b* (((unless (and (posp bits) (posp reps) (posp b-c) (posp b-f)
                         (equal (len proof) (ep-proof-length bits reps b-c b-f))
                         (mm-octetsp proof)))
              :invalid)
             (k (ep-limbs-per-coordinate bits))
             (limb-count (* 2 k))
             (z-bytes (ep-transfer-response-bytes bits b-c b-f))
             ((mv magic rest) (a7-read 4 proof))
             ((unless (equal magic *ep-proof-magic*)) :invalid)
             ((mv nh rest) (a7-read 32 rest))
             ((mv k-oct rest) (a7-read *ep-compressed-point-bytes* rest))
             ((mv t-oct rest) (a7-read (* *ep-compressed-point-bytes* limb-count) rest))
             ((when (or (eq nh :invalid) (eq k-oct :invalid) (eq t-oct :invalid))) :invalid)
             (k-point (ep-p256-decompress k-oct))
             (t-points (ep-parse-tom-points limb-count t-oct))
             ((when (or (eq k-point :invalid) (eq t-points :invalid))) :invalid)
             ((mv entries tr-ann rest) (ep-read-transfer-entries (* limb-count reps) rest z-bytes))
             ((when (eq entries :invalid)) :invalid)
             ((mv oc-first oc-first-oct oc-z rest) (ep-read-point-scalar-block 9 8 rest))
             ((mv link link-oct link-z rest) (ep-read-point-scalar-block 12 12 rest))
             ((when (or (eq oc-first :invalid) (eq link :invalid))) :invalid)
             ((mv rounds rest) (a7-read-u16 rest))
             ((unless (equal rounds *ep-sm-rounds*)) :invalid)
             ((mv sm sm-first-oct rest) (ep-read-sm-rounds *ep-sm-rounds* rest))
             ((when (or (eq sm :invalid) (not (a7-at-end rest)))) :invalid))
    (list nh k-point k-oct t-points t-oct entries tr-ann oc-first
          oc-first-oct oc-z link link-oct link-z sm sm-first-oct)))

(defun ep-pr-nh (pr) (nth 0 pr))
(defun ep-pr-k (pr) (nth 1 pr))
(defun ep-pr-k-oct (pr) (nth 2 pr))
(defun ep-pr-t (pr) (nth 3 pr))
(defun ep-pr-t-oct (pr) (nth 4 pr))
(defun ep-pr-entries (pr) (nth 5 pr))
(defun ep-pr-tr-ann (pr) (nth 6 pr))
(defun ep-pr-oc-first (pr) (nth 7 pr))
(defun ep-pr-oc-first-oct (pr) (nth 8 pr))
(defun ep-pr-oc-z (pr) (nth 9 pr))
(defun ep-pr-link (pr) (nth 10 pr))
(defun ep-pr-link-oct (pr) (nth 11 pr))
(defun ep-pr-link-z (pr) (nth 12 pr))
(defun ep-pr-sm (pr) (nth 13 pr))
(defun ep-pr-sm-first-oct (pr) (nth 14 pr))

(defthm ep-parse-proof-length
  (implies (not (eq (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f) :invalid))
           (and (mm-octetsp proof)
                (equal (len proof) (ep-proof-length bits reps b-c b-f))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (disable mm-octetsp ep-proof-length ep-limbs-per-coordinate
                               ep-transfer-response-bytes a7-read a7-read-u16 a7-at-end
                               ep-parse-tom-points ep-read-transfer-entries
                               ep-read-point-scalar-block ep-read-sm-rounds))))

;; The lengths of the three recommended configurations in Table A.7.2.5-1.
(assert-event (and (equal (ep-proof-length 64 1 128 16) 123612)
                   (equal (ep-proof-length 96 1 128 16) 123228)
                   (equal (ep-proof-length 128 2 112 8) 123520)))

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local
 (in-theory (disable a7-read a7-read-uint a7-read-u16 a7-at-end mm-octetsp
                     ep-proof-length ep-transfer-response-bytes ep-limbs-per-coordinate
                     ep-tom-decompress mm-decode-g1 ep-p256-decompress)))

(local
 (defthm ep-read-length
   (implies (not (eq (mv-nth 0 (a7-read n octets)) :invalid))
            (equal (len (mv-nth 0 (a7-read n octets))) n))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm ep-parse-tom-points-count
   (implies (not (eq (ep-parse-tom-points count octets) :invalid))
            (equal (len (ep-parse-tom-points count octets)) (nfix count)))
   :hints (("Goal" :induct (ep-parse-tom-points count octets)
            :in-theory (enable a7-at-end)))))

(local
 (defthm ep-parse-scalars-count
   (implies (not (eq (ep-parse-scalars count modulus octets) :invalid))
            (equal (len (ep-parse-scalars count modulus octets)) (nfix count)))
   :hints (("Goal" :induct (ep-parse-scalars count modulus octets)
            :in-theory (enable a7-at-end)))))

(local
 (defthm ep-read-transfer-entry-shape
   (let ((entry (mv-nth 0 (ep-read-transfer-entry octets z-bytes)))
         (announcement (mv-nth 1 (ep-read-transfer-entry octets z-bytes))))
     (implies (not (eq entry :invalid))
              (and (equal (len entry) 5)
                   (equal (len announcement) *ep-transfer-announcement-bytes*)
                   (< (nth 3 entry) *mm-r*)
                   (< (nth 4 entry) *ep-p256-p*))))
   :hints (("Goal" :in-theory (enable ep-read-transfer-entry)))))

(local
 (defthm ep-read-transfer-entries-shape
   (let ((entries (mv-nth 0 (ep-read-transfer-entries count octets z-bytes)))
         (announcements (mv-nth 1 (ep-read-transfer-entries count octets z-bytes))))
     (implies (not (eq entries :invalid))
              (and (equal (len entries) (nfix count))
                   (equal (len announcements) (* *ep-transfer-announcement-bytes* (nfix count))))))
   :hints (("Goal" :induct (ep-read-transfer-entries count octets z-bytes)
            :in-theory (disable ep-read-transfer-entry)))))

(local
 (defthm ep-read-point-scalar-block-shape
   (let ((points (mv-nth 0 (ep-read-point-scalar-block p-count s-count octets)))
         (point-oct (mv-nth 1 (ep-read-point-scalar-block p-count s-count octets)))
         (scalars (mv-nth 2 (ep-read-point-scalar-block p-count s-count octets))))
     (implies (not (eq points :invalid))
              (and (equal (len points) (nfix p-count))
                   (equal (len point-oct) (* *ep-compressed-point-bytes* p-count))
                   (equal (len scalars) (nfix s-count)))))
   :hints (("Goal" :in-theory (disable ep-parse-tom-points ep-parse-scalars)))))

(local
 (defthm ep-read-sm-round-shape
   (let ((round (mv-nth 0 (ep-read-sm-round octets)))
         (first-oct (mv-nth 1 (ep-read-sm-round octets))))
     (implies (not (eq round :invalid))
              (and (equal (len round) 4)
                   (equal (len (nth 0 round)) 14)
                   (< (nth 1 round) *ep-p256-n*)
                   (equal (len (nth 2 round)) 2)
                   (equal (len (nth 3 round)) 12)
                   (equal (len first-oct) *ep-sm-first-bytes*))))
   :hints (("Goal" :in-theory (disable ep-parse-tom-points ep-parse-scalars)))))

(local
 (defthm ep-read-sm-rounds-shape
   (let ((rounds (mv-nth 0 (ep-read-sm-rounds count octets)))
         (first-octets (mv-nth 1 (ep-read-sm-rounds count octets))))
     (implies (not (eq rounds :invalid))
              (and (equal (len rounds) (nfix count))
                   (equal (len first-octets) (* *ep-sm-first-bytes* (nfix count))))))
   :hints (("Goal" :induct (ep-read-sm-rounds count octets)
            :in-theory (disable ep-read-sm-round)))))

(defthm ep-parse-proof-shape
  (let* ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))
         (limb-count (* 2 (ep-limbs-per-coordinate bits)))
         (entry-count (* limb-count reps)))
    (implies (not (eq pr :invalid))
             (and (equal (len pr) 15)
                  (equal (len (ep-pr-nh pr)) 32)
                  (ep-p256-point-p (ep-pr-k pr))
                  (equal (len (ep-pr-k-oct pr)) *ep-compressed-point-bytes*)
                  (equal (len (ep-pr-t pr)) (nfix limb-count))
                  (equal (len (ep-pr-t-oct pr)) (* *ep-compressed-point-bytes* limb-count))
                  (equal (len (ep-pr-entries pr)) (nfix entry-count))
                  (equal (len (ep-pr-tr-ann pr))
                         (* *ep-transfer-announcement-bytes* (nfix entry-count)))
                  (equal (len (ep-pr-oc-first pr)) 9)
                  (equal (len (ep-pr-oc-first-oct pr)) 297)
                  (equal (len (ep-pr-oc-z pr)) 8)
                  (equal (len (ep-pr-link pr)) 12)
                  (equal (len (ep-pr-link-oct pr)) 396)
                  (equal (len (ep-pr-link-z pr)) 12)
                  (equal (len (ep-pr-sm pr)) *ep-sm-rounds*)
                  (equal (len (ep-pr-sm-first-oct pr)) (* *ep-sm-rounds* *ep-sm-first-bytes*)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-parse-tom-points ep-read-transfer-entries
                                     ep-read-point-scalar-block ep-read-sm-rounds))))

(in-theory (disable ep-parse-ecdsa-pop-proof))

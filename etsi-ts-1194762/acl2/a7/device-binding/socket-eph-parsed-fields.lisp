; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "proof-framing")
(include-book "point-framing")
(include-book "socket-public-eph-rows")
(include-book "../envelope/read-framing")

(local (in-theory (disable a7-read a7-read-uint a7-read-u16 a7-at-end mm-octetsp mm-i2osp mm-os2ip
                           ep-proof-length ep-transfer-response-bytes ep-limbs-per-coordinate
                           ep-tom-decompress mm-decode-g1 ep-p256-decompress)))

;; Source scalar records retain the original natural word and its bound.
(defun ep-eph-bounded-scalars (scalars modulus)
  (if (endp scalars)
      (null scalars)
    (and (natp (car scalars)) (< (car scalars) modulus)
         (ep-eph-bounded-scalars (cdr scalars) modulus))))

(defthm ep-eph-parse-scalars-bounded
  (implies (not (eq (ep-parse-scalars count modulus input) :invalid))
           (ep-eph-bounded-scalars (ep-parse-scalars count modulus input) modulus))
  :hints (("Goal" :induct (ep-parse-scalars count modulus input)
                   :in-theory (enable ep-parse-scalars a7-read-uint))))

(defthm ep-eph-bounded-scalar-at
  (implies (and (ep-eph-bounded-scalars scalars modulus) (natp i) (< i (len scalars)))
           (and (natp (nth i scalars)) (< (nth i scalars) modulus)))
  :rule-classes nil
  :hints (("Goal" :induct (nth i scalars))))

;; One encoder handles both the reserved Tom identity word and the finite
;; SEC1 parity word. Both branches invert the exact selected source read.
(defun ep-eph-frame-tom-point (point)
  (if (eq point :identity)
      (mm-i2osp 0 33)
    (ep-frame-finite-point point)))

(defun ep-eph-frame-tom-points (points)
  (if (endp points)
      nil
    (append (ep-eph-frame-tom-point (car points))
            (ep-eph-frame-tom-points (cdr points)))))

(defthm ep-eph-tom-decode-reframe
  (implies (not (eq (ep-tom-decompress word) :invalid))
           (equal (ep-eph-frame-tom-point (ep-tom-decompress word)) word))
  :hints (("Goal" :use (:instance ep-tom-decompress-reframe (octets word)))))

(defthm ep-eph-e1-decode-reframe
  (implies (not (eq (mm-decode-g1 word t) :invalid))
           (equal (mm-point-to-octets-e1 (mm-decode-g1 word t)) word))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero) '(mm-decode-g1)))))

;; The original deterministic decoders return the exact recorded points on
;; their canonical re-encoding, including the permitted identity values.
(defthm ep-eph-tom-decode-recorded-point
  (let ((point (ep-tom-decompress word)))
    (implies (not (eq point :invalid))
             (equal (ep-tom-decompress (ep-eph-frame-tom-point point)) point))))

(defthm ep-eph-e1-decode-recorded-point
  (let ((point (mm-decode-g1 word t)))
    (implies (not (eq point :invalid))
             (equal (mm-decode-g1 (mm-point-to-octets-e1 point) t) point))))

(defthm ep-eph-parse-tom-points-reframe
  (let ((points (ep-parse-tom-points count input)))
    (implies (and (mm-octetsp input) (not (eq points :invalid)))
             (equal (ep-eph-frame-tom-points points) input)))
  :hints (("Goal" :induct (ep-parse-tom-points count input)
                   :in-theory (enable ep-parse-tom-points a7-at-end))
          ("Subgoal *1/6" :use (:instance a7-read-octets-framing
                                (width *ep-compressed-point-bytes*)))
          ("Subgoal *1/1" :in-theory (enable mm-octetsp a7-at-end acl2::unsigned-byte-listp))))

(defun ep-eph-transfer-integer-bounds (entry z-bytes)
  (acl2::b* (((list & & z s1 s2) entry))
    (and (natp z) (< z (expt 2 (* 8 z-bytes)))
         (natp s1) (< s1 *mm-r*)
         (natp s2) (< s2 *ep-p256-p*))))

(defun ep-eph-transfer-points (entry)
  (append (mm-point-to-octets-e1 (nth 0 entry))
          (ep-eph-frame-tom-point (nth 1 entry))))

(defun ep-eph-transfer-rows-bounded (entries z-bytes)
  (if (endp entries)
      (null entries)
    (and (ep-eph-transfer-integer-bounds (car entries) z-bytes)
         (equal (len (ep-eph-transfer-points (car entries))) *ep-transfer-announcement-bytes*)
         (ep-eph-transfer-rows-bounded (cdr entries) z-bytes))))

(defun ep-eph-frame-transfer-points (entries)
  (if (endp entries)
      nil
    (append (ep-eph-transfer-points (car entries))
            (ep-eph-frame-transfer-points (cdr entries)))))

(local
 (defthm ep-eph-transfer-entry-decode-fields
   (let ((entry (mv-nth 0 (ep-read-transfer-entry input z-bytes)))
         (points (mv-nth 1 (ep-read-transfer-entry input z-bytes)))
         (rest (mv-nth 2 (ep-read-transfer-entry input z-bytes))))
     (implies (and (mm-octetsp input) (not (eq entry :invalid)))
              (and (ep-eph-transfer-integer-bounds entry z-bytes)
                   (equal (ep-eph-transfer-points entry) points)
                   (equal (len points) *ep-transfer-announcement-bytes*)
                   (mm-octetsp rest))))
   :hints (("Goal" :use
            ((:instance a7-read-octets-framing (width *mm-p-len*))
             (:instance a7-read-octets-framing (width *ep-compressed-point-bytes*)
               (input (mv-nth 1 (a7-read *mm-p-len* input))))
             (:instance a7-read-uint-framing (width z-bytes)
               (input (mv-nth 1 (a7-read *ep-compressed-point-bytes* (mv-nth 1 (a7-read *mm-p-len* input))))))
             (:instance a7-read-uint-framing (width *mm-s-len*)
               (input (mv-nth 1 (a7-read-uint z-bytes
                        (mv-nth 1 (a7-read *ep-compressed-point-bytes* (mv-nth 1 (a7-read *mm-p-len* input))))))))
             (:instance a7-read-uint-framing (width *mm-s-len*)
               (input (mv-nth 1 (a7-read-uint *mm-s-len* (mv-nth 1 (a7-read-uint z-bytes
                        (mv-nth 1 (a7-read *ep-compressed-point-bytes* (mv-nth 1 (a7-read *mm-p-len* input)))))))))))
            :in-theory (e/d (ep-read-transfer-entry) (ep-eph-frame-tom-point))))))

(defthm ep-eph-transfer-read-rows
  (let ((entries (mv-nth 0 (ep-read-transfer-entries count input z-bytes)))
        (points (mv-nth 1 (ep-read-transfer-entries count input z-bytes)))
        (rest (mv-nth 2 (ep-read-transfer-entries count input z-bytes))))
    (implies (and (mm-octetsp input) (not (eq entries :invalid)))
             (and (ep-eph-transfer-rows-bounded entries z-bytes)
                  (equal (ep-eph-frame-transfer-points entries) points)
                  (mm-octetsp rest))))
  :hints (("Goal" :induct (ep-read-transfer-entries count input z-bytes)
                   :in-theory (e/d (ep-read-transfer-entries)
                     (ep-read-transfer-entry ep-eph-transfer-integer-bounds ep-eph-transfer-points)))))

(defthm ep-eph-transfer-bounds-at
  (implies (and (ep-eph-transfer-rows-bounded entries z-bytes) (natp i) (< i (len entries)))
           (and (ep-eph-transfer-integer-bounds (nth i entries) z-bytes)
                (equal (len (ep-eph-transfer-points (nth i entries))) *ep-transfer-announcement-bytes*)))
  :rule-classes nil
  :hints (("Goal" :induct (nth i entries) :in-theory (disable ep-eph-transfer-integer-bounds))))

(defthm ep-eph-parse-scalars-length
  (implies (not (eq (ep-parse-scalars count modulus input) :invalid))
           (equal (len (ep-parse-scalars count modulus input)) (nfix count)))
  :hints (("Goal" :induct (ep-parse-scalars count modulus input)
                   :in-theory (enable ep-parse-scalars))))

;; The same source block reader supplies the eight curve and twelve link
;; scalar integers. Its actual decoded Tom points yield the retained block.
(defthm ep-eph-point-scalar-read-fields
  (let ((points (mv-nth 0 (ep-read-point-scalar-block point-count scalar-count input)))
        (wire (mv-nth 1 (ep-read-point-scalar-block point-count scalar-count input)))
        (scalars (mv-nth 2 (ep-read-point-scalar-block point-count scalar-count input)))
        (rest (mv-nth 3 (ep-read-point-scalar-block point-count scalar-count input))))
    (implies (and (mm-octetsp input) (not (eq points :invalid)))
             (and (equal (ep-eph-frame-tom-points points) wire)
                  (ep-eph-bounded-scalars scalars *ep-p256-p*)
                  (equal (len scalars) (nfix scalar-count))
                  (mm-octetsp rest))))
  :hints (("Goal" :use
           ((:instance a7-read-octets-framing (width (* *ep-compressed-point-bytes* point-count)))
            (:instance a7-read-octets-framing (width (* *mm-s-len* scalar-count))
              (input (mv-nth 1 (a7-read (* *ep-compressed-point-bytes* point-count) input)))))
           :in-theory (e/d (ep-read-point-scalar-block)
             (ep-parse-tom-points ep-parse-scalars ep-eph-frame-tom-points ep-eph-bounded-scalars)))))

(defun ep-eph-sm-response-bounds (round)
  (acl2::b* (((list & alpha rr pa) round))
    (and (natp alpha) (< alpha *ep-p256-n*)
         (equal (len rr) 2) (ep-eph-bounded-scalars rr *ep-p256-p*)
         (equal (len pa) 12) (ep-eph-bounded-scalars pa *ep-p256-p*))))

(defun ep-eph-sm-rows-bounded (rounds)
  (if (endp rounds)
      (null rounds)
    (and (ep-eph-sm-response-bounds (car rounds))
         (equal (len (ep-eph-frame-tom-points (caar rounds))) *ep-sm-first-bytes*)
         (ep-eph-sm-rows-bounded (cdr rounds)))))

(defun ep-eph-frame-sm-points (rounds)
  (if (endp rounds)
      nil
    (append (ep-eph-frame-tom-points (caar rounds))
            (ep-eph-frame-sm-points (cdr rounds)))))

(local
 (defthm ep-eph-sm-round-read-fields
   (let ((round (mv-nth 0 (ep-read-sm-round input)))
         (wire (mv-nth 1 (ep-read-sm-round input)))
         (rest (mv-nth 2 (ep-read-sm-round input))))
     (implies (and (mm-octetsp input) (not (eq round :invalid)))
              (and (consp round)
                   (ep-eph-sm-response-bounds round)
                   (equal (ep-eph-frame-tom-points (car round)) wire)
                   (equal (len wire) *ep-sm-first-bytes*)
                   (mm-octetsp rest))))
   :hints (("Goal" :use
            ((:instance a7-read-octets-framing (width *ep-sm-first-bytes*))
             (:instance a7-read-uint-framing (width *mm-s-len*)
               (input (mv-nth 1 (a7-read *ep-sm-first-bytes* input))))
             (:instance a7-read-octets-framing (width 64)
               (input (mv-nth 1 (a7-read-uint *mm-s-len* (mv-nth 1 (a7-read *ep-sm-first-bytes* input))))))
             (:instance a7-read-octets-framing (width 384)
               (input (mv-nth 1 (a7-read 64
                        (mv-nth 1 (a7-read-uint *mm-s-len* (mv-nth 1 (a7-read *ep-sm-first-bytes* input)))))))))
            :in-theory (e/d (ep-read-sm-round)
              (ep-parse-tom-points ep-parse-scalars ep-eph-frame-tom-points ep-eph-bounded-scalars))))))

(defthm ep-eph-sm-read-rows
  (let ((rounds (mv-nth 0 (ep-read-sm-rounds count input)))
        (wire (mv-nth 1 (ep-read-sm-rounds count input)))
        (rest (mv-nth 2 (ep-read-sm-rounds count input))))
    (implies (and (mm-octetsp input) (not (eq rounds :invalid)))
             (and (ep-eph-sm-rows-bounded rounds)
                  (equal (ep-eph-frame-sm-points rounds) wire)
                  (mm-octetsp rest))))
  :hints (("Goal" :induct (ep-read-sm-rounds count input)
                   :in-theory (e/d (ep-read-sm-rounds)
                     (ep-read-sm-round ep-eph-sm-response-bounds ep-eph-frame-tom-points)))))

(defthm ep-eph-sm-bounds-at
  (implies (and (ep-eph-sm-rows-bounded rounds) (natp i) (< i (len rounds)))
           (and (ep-eph-sm-response-bounds (nth i rounds))
                (equal (len (ep-eph-frame-tom-points (car (nth i rounds)))) *ep-sm-first-bytes*)))
  :rule-classes nil
  :hints (("Goal" :induct (nth i rounds)
                   :in-theory (disable ep-eph-sm-response-bounds ep-eph-frame-tom-points))))

(local
 (defthm ep-eph-read-suffix-octets
   (implies (mm-octetsp input) (mm-octetsp (mv-nth 1 (a7-read width input))))
   :hints (("Goal" :use a7-read-octets-framing
                   :in-theory (enable a7-read)))))

(local
 (defthm ep-eph-read-uint-suffix-octets
   (implies (mm-octetsp input) (mm-octetsp (mv-nth 1 (a7-read-uint width input))))
   :hints (("Goal" :in-theory (enable a7-read-uint)))))

(local
 (defthm ep-eph-read-prefix-octets
   (implies (and (mm-octetsp input) (not (eq (mv-nth 0 (a7-read width input)) :invalid)))
            (mm-octetsp (mv-nth 0 (a7-read width input))))
   :hints (("Goal" :use a7-read-octets-framing))))

(local
 (defthm ep-eph-read-u16-suffix-octets
   (implies (mm-octetsp input) (mm-octetsp (mv-nth 1 (a7-read-u16 input))))
   :hints (("Goal" :in-theory (enable a7-read-u16)))))

;; All the arrays come from one successful parse of the original proof. The
;; decoded rows re-encode to their actual retained first-message blocks.
(defthm ep-eph-parsed-device-row-fields
  (let* ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))
         (z-bytes (ep-transfer-response-bytes bits b-c b-f)))
    (implies (not (eq pr :invalid))
             (and (ep-eph-transfer-rows-bounded (ep-pr-entries pr) z-bytes)
                  (equal (ep-eph-frame-transfer-points (ep-pr-entries pr)) (ep-pr-tr-ann pr))
                  (equal (ep-eph-frame-tom-points (ep-pr-t pr)) (ep-pr-t-oct pr))
                  (equal (ep-eph-frame-tom-points (ep-pr-oc-first pr)) (ep-pr-oc-first-oct pr))
                  (ep-eph-bounded-scalars (ep-pr-oc-z pr) *ep-p256-p*)
                  (equal (len (ep-pr-oc-z pr)) 8)
                  (equal (ep-eph-frame-tom-points (ep-pr-link pr)) (ep-pr-link-oct pr))
                  (ep-eph-bounded-scalars (ep-pr-link-z pr) *ep-p256-p*)
                  (equal (len (ep-pr-link-z pr)) 12)
                  (ep-eph-sm-rows-bounded (ep-pr-sm pr))
                  (equal (ep-eph-frame-sm-points (ep-pr-sm pr)) (ep-pr-sm-first-oct pr)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-parse-ecdsa-pop-proof)
       (ep-read-transfer-entries ep-read-point-scalar-block ep-read-sm-rounds ep-parse-tom-points
        ep-eph-transfer-rows-bounded ep-eph-frame-transfer-points ep-eph-frame-tom-points
        ep-eph-bounded-scalars ep-eph-sm-rows-bounded ep-eph-frame-sm-points)))))

;; The same per-row facts at the actual selected source parse from the full
;; public-table acceptance. This uses no additional agreement with a
;; deterministic SHA or SHAKE invocation.
(defthm ep-public-accepted-eph-parsed-row-fields
  (let* ((pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (parsed (a7-parse-presentation presentation issuers request))
         (device (ep-prepare-public-device-operands sha shake issuers request presentation p))
         (bits (nth 2 device))
         (inputs (nth 3 device))
         (pr (nth 0 inputs))
         (decoded (nth 1 inputs))
         (z-bytes (ep-transfer-response-bytes bits (nth 3 decoded) (nth 4 decoded))))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp p) (< p (len (a7-req-plugins request)))
                  (natp k) (< k (len issuers))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (equal (ep-frame-parsed-proof pr bits (nth 3 decoded) (nth 4 decoded)) (nth p (nth 1 parsed)))
                  (ep-eph-transfer-rows-bounded (ep-pr-entries pr) z-bytes)
                  (equal (ep-eph-frame-transfer-points (ep-pr-entries pr)) (ep-pr-tr-ann pr))
                  (equal (ep-eph-frame-tom-points (ep-pr-t pr)) (ep-pr-t-oct pr))
                  (equal (ep-eph-frame-tom-points (ep-pr-oc-first pr)) (ep-pr-oc-first-oct pr))
                  (ep-eph-bounded-scalars (ep-pr-oc-z pr) *ep-p256-p*)
                  (equal (len (ep-pr-oc-z pr)) 8)
                  (equal (ep-eph-frame-tom-points (ep-pr-link pr)) (ep-pr-link-oct pr))
                  (ep-eph-bounded-scalars (ep-pr-link-z pr) *ep-p256-p*)
                  (equal (len (ep-pr-link-z pr)) 12)
                  (ep-eph-sm-rows-bounded (ep-pr-sm pr))
                  (equal (ep-eph-frame-sm-points (ep-pr-sm pr)) (ep-pr-sm-first-oct pr)))))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-public-accepted-eph-prepared-rows
            (:instance ep-eph-parsed-device-row-fields
              (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
              (bits (nth 2 (ep-prepare-public-device-operands sha shake issuers request presentation p)))
              (reps (nth 2 (nth 1 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
              (b-c (nth 3 (nth 1 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
              (b-f (nth 4 (nth 1 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))))
           :in-theory (union-theories (theory 'ground-zero) '(ep-pr-sm)))))

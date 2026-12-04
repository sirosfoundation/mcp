; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "encoding")
(local (include-book "../../etsi/encoding"))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (in-theory (disable a7-read a7-read-uint mm-octetsp mm-i2osp mm-os2ip)))

;; Invert a successful fixed-width read and preserve its unread suffix.
(defthm a7-read-octets-framing
  (let ((value (mv-nth 0 (a7-read width input)))
        (rest (mv-nth 1 (a7-read width input))))
    (implies (and (mm-octetsp input) (not (eq value :invalid)))
             (and (equal (len value) width)
                  (mm-octetsp value)
                  (mm-octetsp rest)
                  (equal (append value rest) input))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable a7-read mm-octetsp))))

(local
 (defthm a7-mm-os2ip-cd5
   (equal (mm-os2ip input) (os2ip input))
   :hints (("Goal" :in-theory (enable mm-os2ip os2ip)))))

(local
 (defthm a7-mm-i2osp-cd5
   (equal (mm-i2osp value width) (i2osp value width))
   :hints (("Goal" :in-theory (enable mm-i2osp i2osp)))))

(local (in-theory (disable a7-mm-os2ip-cd5 a7-mm-i2osp-cd5)))

;; Re-encode a canonical big-endian word of exactly its original width.
(defthm a7-frame-integer-word
  (implies (and (mm-octetsp input) (equal (len input) width))
           (equal (mm-i2osp (mm-os2ip input) width) input))
  :rule-classes nil
  :hints (("Goal"
           :use (:instance i2osp-of-os2ip (octets input) (n (len input)))
           :in-theory (e/d (mm-octetsp a7-mm-os2ip-cd5 a7-mm-i2osp-cd5)
                           (i2osp-of-os2ip)))))

;; Recover the canonical big-endian word and the bound of its integer.
(defthm a7-read-uint-framing
  (let ((value (mv-nth 0 (a7-read-uint width input)))
        (rest (mv-nth 1 (a7-read-uint width input))))
    (implies (and (mm-octetsp input) (not (eq value :invalid)))
             (and (natp value)
                  (< value (expt 2 (* 8 width)))
                  (mm-octetsp rest)
                  (equal (append (mm-i2osp value width) rest) input))))
  :rule-classes nil
  :hints (("Goal" :use (a7-read-octets-framing
                         (:instance i2osp-of-os2ip (n width) (octets (mv-nth 0 (a7-read width input))))
                         (:instance os2ip-upper-bound (octets (mv-nth 0 (a7-read width input)))))
           :in-theory (e/d (a7-read-uint mm-octetsp a7-mm-os2ip-cd5 a7-mm-i2osp-cd5)
                           (i2osp-of-os2ip (:linear os2ip-upper-bound))))))

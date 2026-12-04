; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Interpret a successful device challenge read directly on the caller's
; public tables. The transfer digest is big-endian and the SHAKE bit
; stream is little-endian within each octet, also for separate-pa.

(in-package "ETSI-CD")
(include-book "socket-device-read-only")
(include-book "socket-public-xmd-encoding")

(local
 (defun ep-index-derivation-row (count i j)
   (if (or (zp j) (zp count)) (list count i j)
     (ep-index-derivation-row (1- count) (1+ i) (1- j)))))

(defthm ep-read-only-nth-derivation-row
  (let ((rows (ep-read-only-derivation-rows sha shake role count i root b-c)))
    (implies (and (natp count) (natp i) (natp j) (< j count) (not (mm-failp rows)))
             (equal (nth j rows) (ep-read-only-derivation-row sha shake role root (+ i j) b-c))))
  :rule-classes nil
  :hints (("Goal" :induct (ep-index-derivation-row count i j)
                  :expand ((ep-read-only-derivation-rows sha shake role count i root b-c))
                  :in-theory (e/d (mm-failp)
                                  (ep-read-only-derivation-row)))))

(defthm ep-public-challenge-transfer-word
  (let* ((input (ep-derivation-input :transfer root i))
         (word (ep-read-only-sha256 sha input)))
    (implies (and (true-listp word) (equal (len word) 32) (natp width) (<= width 32))
      (equal (ep-read-only-derivation-row sha shake :transfer root i (* 8 width))
             (acl2::logtail (* 8 (- 32 width)) (mm-os2ip word)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-transfer-prefix-as-high-bits
                           (bytes (ep-read-only-sha256 sha (ep-derivation-input :transfer root i)))
                           (n width)))
                  :in-theory (e/d (ep-read-only-derivation-row ep-derivation-address ep-read-only-raw-digest)
                                  (ep-transfer-prefix ep-derivation-input ep-read-only-sha256 mm-os2ip
                                   acl2::logtail)))))

(defthm ep-public-challenge-field-word
  (let* ((address (ep-derivation-address role root i)) (dst (cadr address)) (msg (caddr address)))
    (implies (and (member-eq role '(:pa :on-curve :link)) (not (mm-failp msg))
                  (ep-public-xmd-three-replies sha msg dst))
      (equal (ep-read-only-derivation-row sha shake role root i b-c)
             (mod (ep-numeric-fixed-expand sha msg dst) *ep-p256-p*))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-public-xmd-word-is-numeric-fixed-expand
                           (msg (caddr (ep-derivation-address role root i)))
                           (dst (cadr (ep-derivation-address role root i))) (modulus *ep-p256-p*)))
                  :in-theory (e/d (ep-read-only-derivation-row ep-derivation-address ep-read-only-raw-digest
                                   ep-read-only-xmd-word)
                                  (ep-read-only-xmd-48 ep-numeric-fixed-expand ep-derivation-input
                                   ep-reduce-word mod mm-failp ep-public-xmd-three-replies)))))

(defthm ep-public-device-challenge-selected-rows
  (let* ((out (ep-read-only-ecdsa-pop-challenges sha shake root count b-c profile))
         (block (ep-read-only-shake256-16 shake (ep-derivation-input :sm-bits root 0))))
    (implies (and (not (mm-failp out)) (natp count) (natp j) (< j count)
                  (natp round) (< round 128) (equal (len block) 16))
      (and (equal (nth j (nth 0 out)) (ep-read-only-derivation-row sha shake :transfer root j b-c))
           (equal (nth 1 out) (ep-read-only-derivation-row sha shake :on-curve root 0 b-c))
           (equal (nth 2 out) (ep-read-only-derivation-row sha shake :link root 0 b-c))
           (equal (nth round (nth 3 out)) (acl2::getbit round (ep-sm-little-endian-word block)))
           (equal (nth round (nth 4 out))
                  (if (equal profile *ep-profile-shared*) (acl2::getbit round (ep-sm-little-endian-word block))
                    (ep-read-only-derivation-row sha shake :pa root round b-c))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-read-only-nth-derivation-row (role :transfer) (i 0))
                 (:instance ep-read-only-nth-derivation-row (role :pa) (count *ep-sm-rounds*) (i 0) (j round))
                 (:instance ep-sm-round-is-bit-of-word
                      (bytes (ep-read-only-shake256-16 shake (ep-derivation-input :sm-bits root 0)))))
           :in-theory (e/d (ep-read-only-ecdsa-pop-challenges ep-read-only-raw-digest ep-derivation-address mm-failp)
                           (ep-read-only-derivation-rows ep-read-only-derivation-row ep-derivation-input
                            ep-read-only-shake256-16 acl2::getbit ep-sm-little-endian-word ep-sm-round-bits)))))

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

;; Finite transcripts of the public SHA and SHAKE tables have a fixed
;; output width. Completeness of the table outside this trace is immaterial.
(defun ep-finite-reply-table-p (table width)
  (if (atom table) (null table)
    (and (consp (car table)) (mm-octetsp (cdar table)) (equal (len (cdar table)) width)
         (ep-finite-reply-table-p (cdr table) width))))

(local
 (defthm ep-lookup-in-finite-reply-table
   (let ((cell (assoc-equal input table)))
     (implies (and (ep-finite-reply-table-p table width) (consp cell))
              (and (mm-octetsp (cdr cell)) (equal (len (cdr cell)) width))))
   :hints (("Goal" :induct (ep-finite-reply-table-p table width)
                    :in-theory (enable ep-finite-reply-table-p assoc-equal)))))

(local
 (defthm ep-available-sha-reply-width
   (let ((reply (ep-read-only-sha256 sha input)))
     (implies (and (ep-finite-reply-table-p sha 32) (not (mm-failp reply)))
              (and (mm-octetsp reply) (equal (len reply) 32))))
   :hints (("Goal" :use (:instance ep-lookup-in-finite-reply-table (table sha) (width 32))
                   :in-theory (e/d (ep-read-only-sha256 mm-failp)
                               (ep-finite-reply-table-p mm-octetsp assoc-equal))))))

(defthm ep-public-xmd-presence-from-success
  (implies (and (ep-finite-reply-table-p sha 32) (natp (ep-read-only-xmd-word sha msg dst modulus)))
           (ep-public-xmd-three-replies sha msg dst))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-available-sha-reply-width (input (ep-xmd-b0-input msg dst)))
                 (:instance ep-available-sha-reply-width
                    (input (ep-xmd-block-input (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst)) 1 dst)))
                 (:instance ep-available-sha-reply-width
                    (input (let* ((b0 (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst)))
                                  (b1 (ep-read-only-sha256 sha (ep-xmd-block-input b0 1 dst))))
                             (ep-xmd-block-input (mm-strxor b0 b1) 2 dst)))))
           :in-theory (e/d (ep-public-xmd-three-replies ep-read-only-xmd-word ep-read-only-xmd-48
                            ep-reduce-word mm-failp natp)
                           (ep-finite-reply-table-p ep-read-only-sha256 ep-xmd-b0-input
                            ep-xmd-block-input mm-os2ip mm-strxor mm-octetsp mod)))))

(defthm ep-public-xmd-numeric-on-accepted-read
  (let ((word (ep-read-only-xmd-word sha msg dst modulus)))
    (implies (and (ep-finite-reply-table-p sha 32) (natp word) (posp modulus))
             (equal word (mod (ep-numeric-fixed-expand sha msg dst) modulus))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-xmd-presence-from-success ep-public-xmd-word-is-numeric-fixed-expand)
                  :in-theory (e/d (ep-read-only-xmd-word ep-read-only-xmd-48 ep-reduce-word mm-failp natp)
                                  (ep-read-only-sha256 ep-xmd-b0-input ep-xmd-block-input mm-os2ip mm-strxor
                                   ep-public-xmd-three-replies ep-numeric-fixed-expand mod)))))

(defthm ep-accepted-device-field-read-numeric
  (let* ((row (ep-read-only-derivation-row sha shake role root i b-c))
         (addr (ep-derivation-address role root i)))
    (implies (and (ep-finite-reply-table-p sha 32) (member-eq role '(:pa :on-curve :link))
                  (natp row))
             (equal row (mod (ep-numeric-fixed-expand sha (caddr addr) (cadr addr)) *ep-p256-p*))))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-public-xmd-numeric-on-accepted-read
                         (msg (caddr (ep-derivation-address role root i)))
                         (dst (cadr (ep-derivation-address role root i)))
                         (modulus *ep-p256-p*))
                  :in-theory (e/d (ep-read-only-derivation-row ep-derivation-address ep-read-only-raw-digest
                                   ep-read-only-xmd-word ep-reduce-word mm-failp natp)
                                  (ep-read-only-xmd-48 ep-numeric-fixed-expand ep-derivation-input
                                   ep-finite-reply-table-p mm-os2ip mod)))))

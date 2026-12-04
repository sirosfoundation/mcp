; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-bbs-address")
(include-book "oracle-projections")
(local (include-book "kestrel/bv/logxor" :dir :system))
(local (include-book "kestrel/bv/rules" :dir :system))
(local (include-book "kestrel/bv-lists/packbv-theorems" :dir :system))

(local
 (defthm ep-length-of-strxor
   (implies (equal (len a) (len b))
            (equal (len (mm-strxor a b)) (len a)))
   :hints (("Goal" :induct (mm-strxor a b)))))

(local
 (defthm ep-os2ip-cons-octet
   (implies (unsigned-byte-p 8 x)
            (equal (mm-os2ip (cons x xs))
                   (acl2::logapp (* 8 (len xs)) (mm-os2ip xs) x)))
   :hints (("Goal" :expand ((acl2::packbv (+ 1 (len xs)) 8 (cons x xs)))
                   :in-theory (e/d (mm-os2ip acl2::bvcat)
                                   (acl2::packbv acl2::logapp acl2::bvchop))))))

(local
 (defthm ep-os2ip-empty-width
   (implies (equal (len xs) 0) (equal (mm-os2ip xs) 0))
   :hints (("Goal" :in-theory (enable mm-os2ip acl2::packbv)))))
(local
 (defthm ep-xor-step
   (implies (and (unsigned-byte-p 8 x) (unsigned-byte-p 8 y)
                 (equal (len xs) (len ys))
                 (equal (mm-os2ip (mm-strxor xs ys)) (logxor (mm-os2ip xs) (mm-os2ip ys))))
            (equal (mm-os2ip (mm-strxor (cons x xs) (cons y ys)))
                   (logxor (mm-os2ip (cons x xs)) (mm-os2ip (cons y ys)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance acl2::logxor-of-logapp-and-logapp
                               (n (* 8 (len xs))) (a (mm-os2ip xs)) (b (mm-os2ip ys))
                               (c x) (d y)))
                   :expand ((mm-strxor (cons x xs) (cons y ys)))
                   :in-theory (e/d (ep-os2ip-cons-octet ep-length-of-strxor)
                               (mm-os2ip acl2::logapp logxor unsigned-byte-p
                                acl2::logxor-of-logapp-and-logapp))))))
(defthm ep-os2ip-strxor-is-logxor
  (implies (and (acl2::unsigned-byte-listp 8 a) (acl2::unsigned-byte-listp 8 b)
                (equal (len a) (len b)))
           (equal (mm-os2ip (mm-strxor a b))
                  (logxor (mm-os2ip a) (mm-os2ip b))))
  :rule-classes nil
  :hints (("Goal" :induct (mm-strxor a b) :do-not-induct t
                  :in-theory (e/d (mm-strxor) (mm-os2ip logxor acl2::logapp)))
          ("Subgoal *1/2" :use ((:instance ep-xor-step (x (car a)) (y (car b))
                                                (xs (cdr a)) (ys (cdr b))))
                          :in-theory (e/d () (mm-os2ip mm-strxor logxor acl2::logapp)))))

(local
 (defthm ep-digest-plus-half
   (implies (and (acl2::unsigned-byte-listp 8 b1) (acl2::unsigned-byte-listp 8 b2)
                 (equal (len b1) 32) (equal (len b2) 32))
            (equal (mm-os2ip (take 48 (append b1 b2)))
                   (+ (* (expt 2 128) (mm-os2ip b1)) (floor (mm-os2ip b2) (expt 2 128)))))
   :hints (("Goal" :use ((:instance acl2::packbv-of-append (itemcount 48) (itemsize 8)
                                      (l1 b1) (l2 (take 16 b2)))
                         (:instance ep-transfer-prefix-as-high-bits (bytes b2) (n 16)))
                   :in-theory (e/d (mm-os2ip ep-transfer-prefix acl2::bvcat acl2::logapp acl2::logtail)
                               (acl2::packbv acl2::packbv-of-append floor acl2::bvchop
                                acl2::logtail-of-packbv-with-take))))))

;; This is the integer assembled by Lean's SharedShaXmd.fixedExpand:
;; b1 followed by the high 128 bits of b2, with a bytewise XOR in the
;; third primitive address. Repeated addresses read the same table cell.
(defthm ep-public-xmd-word-numeric
  (let* ((b0 (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst)))
         (b1 (ep-read-only-sha256 sha (ep-xmd-block-input b0 1 dst)))
         (b2 (ep-read-only-sha256 sha (ep-xmd-block-input (mm-strxor b0 b1) 2 dst))))
    (implies (and (<= (len dst) 255) (ep-public-xmd-three-replies sha msg dst) (posp modulus))
             (and (equal (mm-os2ip (mm-strxor b0 b1)) (logxor (mm-os2ip b0) (mm-os2ip b1)))
                  (equal (ep-read-only-xmd-word sha msg dst modulus)
                         (mod (+ (* (expt 2 128) (mm-os2ip b1)) (floor (mm-os2ip b2) (expt 2 128)))
                              modulus)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-digest-plus-half (b1 (ep-read-only-sha256 sha (ep-xmd-block-input
                       (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst)) 1 dst))) (b2 (let* ((b0 (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst)))
                 (b1 (ep-read-only-sha256 sha (ep-xmd-block-input b0 1 dst))))
            (ep-read-only-sha256 sha (ep-xmd-block-input (mm-strxor b0 b1) 2 dst)))))
                 (:instance ep-os2ip-strxor-is-logxor
                      (a (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst)))
                      (b (ep-read-only-sha256 sha (ep-xmd-block-input
                              (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst)) 1 dst)))))
           :in-theory (e/d (ep-public-xmd-three-replies ep-read-only-xmd-word ep-read-only-xmd-48
                            ep-reduce-word mm-octetsp mm-failp)
                           (ep-read-only-sha256 ep-xmd-b0-input ep-xmd-block-input mm-os2ip mm-strxor
                            mod floor take logxor expt)))))


(local
 (defthm ep-digest-word-reencode
   (implies (and (mm-octetsp x) (equal (len x) 32))
            (equal (mm-i2osp (mm-os2ip x) 32) x))
   :hints (("Goal" :in-theory (enable mm-os2ip mm-i2osp mm-octetsp)))))

(local
 (defthm ep-octetsp-of-strxor
   (implies (and (mm-octetsp a) (mm-octetsp b)) (mm-octetsp (mm-strxor a b)))
   :hints (("Goal" :induct (mm-strxor a b)
                   :in-theory (e/d (mm-octetsp mm-strxor) (unsigned-byte-p logxor))))))

(local
 (defthm ep-xor-digest-reencode
   (implies (and (mm-octetsp a) (mm-octetsp b) (equal (len a) 32) (equal (len b) 32))
            (equal (mm-i2osp (logxor (mm-os2ip a) (mm-os2ip b)) 32) (mm-strxor a b)))
   :hints (("Goal" :use (ep-os2ip-strxor-is-logxor (:instance ep-digest-word-reencode (x (mm-strxor a b))))
                   :in-theory (e/d (mm-octetsp) (mm-os2ip mm-i2osp mm-strxor logxor))))))

;; Interpret the same three SHA cells through the native 256-bit integer
;; API, encoding each block seed big-endian. The first digest contributes
;; all its bytes; the second contributes its most significant 16 bytes.
(defun ep-numeric-fixed-expand (sha msg dst)
  (let* ((b0 (mm-os2ip (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst))))
         (b1 (mm-os2ip (ep-read-only-sha256 sha (ep-xmd-block-input (mm-i2osp b0 32) 1 dst))))
         (b2 (mm-os2ip (ep-read-only-sha256 sha
                         (ep-xmd-block-input (mm-i2osp (logxor b0 b1) 32) 2 dst)))))
    (+ (* (expt 2 128) b1) (floor b2 (expt 2 128)))))

(defthm ep-public-xmd-word-is-numeric-fixed-expand
  (implies (and (<= (len dst) 255) (ep-public-xmd-three-replies sha msg dst) (posp modulus))
           (equal (ep-read-only-xmd-word sha msg dst modulus)
                  (mod (ep-numeric-fixed-expand sha msg dst) modulus)))
  :rule-classes nil
  :hints (("Goal" :use ep-public-xmd-word-numeric
                  :in-theory (union-theories (theory 'minimal-theory)
                              '(ep-numeric-fixed-expand ep-public-xmd-three-replies
                                ep-digest-word-reencode ep-xor-digest-reencode)))))

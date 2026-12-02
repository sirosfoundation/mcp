; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Byte projections of the raw challenge interfaces. SHA256 and XMD words
; are big-endian. SHAKE round zero uses the low bit of its first octet.

(in-package "ETSI-CD")

(include-book "oracle-transcripts")
(local (include-book "std/lists/take" :dir :system))
(include-book "kestrel/bv-lists/packbv-little" :dir :system)
(local (include-book "kestrel/lists-light/reverse-list" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/minus" :dir :system))

(local
 (defthm ep-shake-output-length
   (implies (not (mm-failp (ep-shake256-16 input)))
            (equal (len (ep-shake256-16 input)) 16))
   :hints (("Goal" :in-theory (e/d (ep-shake256-16 keccak::b2h keccak::len-mult-of-8p)
                                   (keccak::keccak-c keccak::h2b
                                    keccak::k-string-to-bitstring))))))

(local
 (defthm ep-xmd-output-length
   (implies (not (mm-failp (mm-expand-message-xmd payload dst 48)))
            (equal (len (mm-expand-message-xmd payload dst 48)) 48))
   :hints (("Goal" :in-theory (e/d (mm-expand-message-xmd)
                                   (sha2::sha-256-bytes mm-i2osp mm-xmd-blocks
                                    mm-expand-message-xmd-48-abort))))))

(defthm ep-raw-digest-length
  (implies (not (mm-failp (ep-raw-digest address)))
           (equal (len (ep-raw-digest address))
                  (case (car address)
                    (:sha256 32)
                    (:shake256-16 16)
                    (:xmd-sha256-48 48)
                    (otherwise 0))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (a7-sha256)
                                  (ep-shake256-16 mm-expand-message-xmd sha2::sha-256-bytes)))))

(defthm ep-raw-xmd-word-width
  (implies (and (eq (car address) :xmd-sha256-48)
                (not (mm-failp (ep-raw-digest address))))
           (unsigned-byte-p 384 (mm-os2ip (ep-raw-digest address))))
  :rule-classes nil
  :hints (("Goal" :use (ep-raw-digest-length)
                  :in-theory (e/d (mm-os2ip) (ep-raw-digest mm-failp unsigned-byte-p)))))

;; Registered transfer widths are octet-aligned. For an n-octet prefix,
;; this is the high 8n bits of the big-endian 256-bit SHA-256 reply.
(defthm ep-transfer-prefix-as-high-bits
  (implies (and (true-listp bytes) (equal (len bytes) 32)
                (natp n) (<= n 32))
           (equal (ep-transfer-prefix bytes (* 8 n))
                  (acl2::logtail (* 8 (- 32 n)) (mm-os2ip bytes))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance acl2::logtail-of-packbv-with-take
                                   (n (- 32 n)) (itemcount 32) (itemsize 8) (items bytes)))
                  :in-theory (e/d (mm-os2ip)
                                  (acl2::logtail-of-packbv-with-take acl2::logtail acl2::packbv)))))

(defun ep-sm-little-endian-word (bytes)
  (let ((bits (keccak::h2b bytes)))
    (acl2::packbv-little (len bits) 1 bits)))

(defthm ep-sm-round-is-bit-of-octet
  (implies (and (not (mm-failp bytes)) (natp round) (< round (* 8 (len bytes))))
           (equal (nth round (ep-sm-round-bits bytes))
                  (acl2::getbit (mod round 8) (nth (floor round 8) bytes))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-sm-round-bits keccak::h2b)
                                  (acl2::bytes-to-bits-little acl2::getbit floor mod)))))

(local
 (defthm ep-little-endian-getbit
   (implies (and (natp round) (< round (len bits)))
            (equal (acl2::getbit round (acl2::packbv-little (len bits) 1 bits))
                   (acl2::getbit 0 (nth round bits))))
   :hints (("Goal" :in-theory (e/d (acl2::packbv-little)
                                   (acl2::getbit acl2::packbv acl2::reverse-list))))))

;; This 128-bit little-endian representative is the high component of
;; the padded Lean SM word. Its bit i is exactly the Annex round i.
(defthm ep-sm-round-is-bit-of-word
  (implies (and (not (mm-failp bytes)) (equal (len bytes) 16)
                (natp round) (< round 128))
           (equal (acl2::getbit round (ep-sm-little-endian-word bytes))
                  (nth round (ep-sm-round-bits bytes))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-little-endian-getbit (bits (keccak::h2b bytes)))
                         (:instance ep-sm-round-is-bit-of-octet))
                  :in-theory (e/d (keccak::h2b ep-sm-round-bits)
                                  (ep-little-endian-getbit acl2::bytes-to-bits-little
                                   acl2::getbit floor mod)))))

(defthm ep-sm-word-width
  (implies (equal (len bytes) 16)
           (unsigned-byte-p 128 (ep-sm-little-endian-word bytes)))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (keccak::h2b)
                                  (acl2::bytes-to-bits-little unsigned-byte-p)))))

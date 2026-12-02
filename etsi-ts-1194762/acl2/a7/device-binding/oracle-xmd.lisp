; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Expose the SHA-256 calls made inside a 48-octet XMD expansion. A tagged
; XMD address is a useful interface, but an experiment sharing a SHA-256
; oracle with the direct device calls must account for these three keys.

(in-package "ETSI-CD")

(include-book "oracle-transcripts")
(local (include-book "kestrel/lists-light/append" :dir :system))

(defun ep-xmd-dst-prime (dst)
  (append dst (mm-i2osp (len dst) 1)))

(defun ep-xmd-b0-input (msg dst)
  (append (mm-i2osp 0 64) msg (mm-i2osp 48 2)
          (mm-i2osp 0 1) (ep-xmd-dst-prime dst)))

(defun ep-xmd-block-input (seed round dst)
  (append seed (mm-i2osp round 1) (ep-xmd-dst-prime dst)))

(defun ep-xmd-48-sha256-inputs (msg dst)
  (let* ((input0 (ep-xmd-b0-input msg dst))
         (b0 (a7-sha256 input0))
         (input1 (ep-xmd-block-input b0 1 dst))
         (b1 (a7-sha256 input1))
         (input2 (ep-xmd-block-input (mm-strxor b0 b1) 2 dst)))
    (list input0 input1 input2)))

(local
 (defthm ep-xmd-end-after-two-blocks
   (equal (mm-xmd-blocks 3 2 b0 last-block dst-prime) last-block)
   :hints (("Goal" :expand ((mm-xmd-blocks 3 2 b0 last-block dst-prime))))))

(local
 (defthm ep-xmd-two-blocks
   (equal (mm-xmd-blocks 2 2 b0 b1 dst-prime)
          (append b1 (sha2::sha-256-bytes
                      (append (mm-strxor b0 b1) (mm-i2osp 2 1) dst-prime))))
   :hints (("Goal" :expand ((mm-xmd-blocks 2 2 b0 b1 dst-prime))
                   :in-theory (disable mm-xmd-blocks sha2::sha-256-bytes mm-strxor mm-i2osp)))))

(defthm ep-xmd-48-via-sha256-inputs
  (implies (<= (len dst) 255)
           (let ((calls (ep-xmd-48-sha256-inputs msg dst)))
             (equal (mm-expand-message-xmd msg dst 48)
                    (take 48 (append (a7-sha256 (nth 1 calls))
                                     (a7-sha256 (nth 2 calls)))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (mm-expand-message-xmd a7-sha256 mm-failp)
                                  (mm-xmd-blocks sha2::sha-256-bytes mm-strxor mm-i2osp take)))))

(defthm ep-xmd-b0-input-is-zero-prefixed
  (equal (car (ep-xmd-b0-input msg dst)) 0)
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-xmd-dst-prime))))

;; Within a fixed DST, the b0 framing keeps the entire existing byte
;; payload. It inherits whatever statement binding that role has proved.
(defthm ep-xmd-b0-input-injective-for-dst
  (implies (and (true-listp msg1) (true-listp msg2)
                (equal (ep-xmd-b0-input msg1 dst) (ep-xmd-b0-input msg2 dst)))
           (equal msg1 msg2))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-xmd-dst-prime))))

;; A same-DST repetition at b1 for different messages gives a SHA-256
;; collision at their distinct b0 preimages. For b2, the seed is XOR:
;; equal seeds are an address alias even without claiming a SHA output
;; collision. Expanded XMD keys cannot be treated as independent solely
;; from the distinct high-level interfaces.
(defthm ep-xmd-b1-repetition-gives-b0-collision
  (let* ((first0 (ep-xmd-b0-input msg1 dst))
         (second0 (ep-xmd-b0-input msg2 dst))
         (first1 (ep-xmd-block-input (a7-sha256 first0) 1 dst))
         (second1 (ep-xmd-block-input (a7-sha256 second0) 1 dst)))
    (implies (and (true-listp msg1) (true-listp msg2)
                  (not (equal msg1 msg2))
                  (equal first1 second1))
             (and (not (equal first0 second0))
                  (equal (a7-sha256 first0) (a7-sha256 second0)))))
  :rule-classes nil
  :hints (("Goal" :use ep-xmd-b0-input-injective-for-dst
                  :in-theory (e/d (ep-xmd-block-input a7-sha256 mm-failp)
                                  (ep-xmd-b0-input ep-xmd-dst-prime sha2::sha-256-bytes)))))

(defthm ep-xmd-b2-alias-is-xor-alias
  (let ((xor1 (mm-strxor b0 b1)) (xor2 (mm-strxor c0 c1)))
    (equal (equal (ep-xmd-block-input xor1 2 dst)
                  (ep-xmd-block-input xor2 2 dst))
           (equal xor1 xor2)))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-xmd-dst-prime mm-strxor))))

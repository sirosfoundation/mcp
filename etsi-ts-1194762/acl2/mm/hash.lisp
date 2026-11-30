; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Octet strings, I2OSP/OS2IP, expand_message_xmd and hash_to_scalar for the SHA-256 suite of
; the ETSI profile "BBS with Committed Disclosures" (TS 119 476-2 Annex A).
;
; Representation (shared by every book in this directory).
;  - An octet string is a true list of naturals below 256 (acl2::unsigned-byte-listp 8).
;  - A scalar is an integer; canonical_scalar (messages.lisp) bounds it by r.
;  - INVALID is the keyword :INVALID and ABORT is :ABORT. Neither is an octet string, an
;    integer or a list, so no output of an operation can be confused with them.
;  - Every name defined here starts with MM- (MM-1 to MM-3), so that these books can be
;    loaded in one session with the books of etsi/, which define their own
;    I2OSP, serialize and so on in the same package.
;
; Only the SHA-256 suite is modelled (expand_message = expand_message_xmd with SHA-256,
; A.5.1). The SHAKE-256 suite is out of scope of these books.

(in-package "ETSI-CD")

(include-book "kestrel/crypto/sha-2/sha-256" :dir :system)
(include-book "kestrel/bv-lists/packbv-and-unpackbv" :dir :system)
(include-book "std/typed-lists/unsigned-byte-listp" :dir :system)
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Constants (A.5.1, A.5.2.1, A.6.2.4.1)

;; A.5.1: the BLS12-381 group order r, common to both ciphersuites.
(defconst *mm-r* #x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001)

;; A.5.1: expand_len = 48 (both suites).
(defconst *mm-expand-len* 48)

;; A.5.1, A.6.2.4.1: P = octet_point_length = 48, S = octet_scalar_length = 32.
(defconst *mm-p-len* 48)
(defconst *mm-s-len* 32)

;; A.2.3: "Quoted ASCII literals (e.g., "COM_DIS_") represent their raw ASCII byte
;; encodings." mm-ascii maps a string literal to that octet string.
(defun mm-chars-to-octets (chars)
  (if (endp chars)
      nil
    (cons (char-code (car chars))
          (mm-chars-to-octets (cdr chars)))))

(defun mm-ascii (str)
  (mm-chars-to-octets (coerce str 'list)))

;; A.5.1: ciphersuite_id of the SHA-256 suite.
(defconst *mm-ciphersuite-id* (mm-ascii "BBS_BLS12381G1_XMD:SHA-256_SSWU_RO_"))

;; A.5.2.1: api_id = ciphersuite_id || "H2G_HM2S_S2S_".
(defconst *mm-api-id* (append *mm-ciphersuite-id* (mm-ascii "H2G_HM2S_S2S_")))

;; ---------------------------------------------------------------------------------------------
;; Octet strings, I2OSP, OS2IP (A.2.3, RFC 8017 §4)

;; A.2.3 is_octets(x): x is an octet string.
(defun mm-octetsp (x)
  (acl2::unsigned-byte-listp 8 x))

;; A.2.3 I2OSP(x, n): the big-endian n-octet encoding of x. RFC 8017 fails with "integer
;; too large" when x >= 256^n; every caller in these books establishes x < 256^n first
;; (serialize checks canonical_scalar or the 64-bit bound; expand_message_xmd aborts before
;; encoding an out-of-range length), so that branch is not modelled.
(defun mm-i2osp (x n)
  (acl2::unpackbv n 8 x))

;; A.2.3 OS2IP(x): the integer whose big-endian encoding is x, without truncation or
;; reduction.
(defun mm-os2ip (octets)
  (acl2::packbv (len octets) 8 octets))

(defthm mm-natp-of-os2ip
  (natp (mm-os2ip octets))
  :rule-classes :type-prescription)

(defthm mm-octetsp-of-i2osp
  (mm-octetsp (mm-i2osp x n)))

(defthm mm-len-of-i2osp
  (implies (natp n)
           (equal (len (mm-i2osp x n)) n)))

(in-theory (disable mm-i2osp mm-os2ip))

;; ---------------------------------------------------------------------------------------------
;; expand_message_xmd (RFC 9380 §5.3.1) with H = SHA-256, b_in_bytes = 32, s_in_bytes = 64.
;; A.2.8 and A.5.1: the SHA-256 suite's expand_message.

;; RFC 9380 §4: strxor(a, b), the bitwise XOR of two octet strings of equal length.
(defun mm-strxor (a b)
  (if (or (endp a) (endp b))
      nil
    (cons (logxor (ifix (car a)) (ifix (car b)))
          (mm-strxor (cdr a) (cdr b)))))

;; RFC 9380 §5.3.1 steps 9-11: given prev = b_(i-1), returns b_(i-1) || b_i || ... || b_ell,
;; where b_i = H(strxor(b_0, b_(i-1)) || I2OSP(i, 1) || DST_prime).
(defun mm-xmd-blocks (i ell b0 prev dst-prime)
  (declare (xargs :measure (nfix (- (+ 1 (nfix ell)) (nfix i)))))
  (if (or (not (natp i)) (not (natp ell)) (> i ell))
      prev
    (append prev
            (mm-xmd-blocks (+ 1 i) ell b0
                           (sha2::sha-256-bytes
                            (append (mm-strxor b0 prev) (mm-i2osp i 1) dst-prime))
                           dst-prime))))

;; RFC 9380 §5.3.1 expand_message_xmd(msg, DST, len_in_bytes).
(defun mm-expand-message-xmd (msg dst len-in-bytes)
  (let ((ell (ceiling len-in-bytes 32)))                         ; 1. ell
    (if (or (> ell 255) (> len-in-bytes 65535) (> (len dst) 255)) ; 2. ABORT if ...
        :abort
      (let* ((dst-prime (append dst (mm-i2osp (len dst) 1)))      ; 3.
             (z-pad (mm-i2osp 0 64))                              ; 4.
             (l-i-b-str (mm-i2osp len-in-bytes 2))                ; 5.
             (msg-prime (append z-pad msg l-i-b-str               ; 6.
                                (mm-i2osp 0 1) dst-prime))
             (b0 (sha2::sha-256-bytes msg-prime))                 ; 7.
             (b1 (sha2::sha-256-bytes                             ; 8.
                  (append b0 (mm-i2osp 1 1) dst-prime)))
             (uniform-bytes (mm-xmd-blocks 2 ell b0 b1 dst-prime))) ; 9.-11.
        (take len-in-bytes uniform-bytes)))))                     ; 12.

;; With len_in_bytes = expand_len = 48 (ell = 2), expand_message_xmd aborts exactly when
;; Length(DST) > 255.
(defthm mm-expand-message-xmd-48-abort
  (equal (equal (mm-expand-message-xmd msg dst 48) :abort)
         (> (len dst) 255)))

(in-theory (disable mm-expand-message-xmd))

;; ---------------------------------------------------------------------------------------------
;; hash_to_scalar (A.6.2.2, the BBS-15 §4.2.2 computation; BBS-12 §4.2.2 has the same text)

;; A.6.2.2 hash_to_scalar(msg_octets, dst):
;;   IF Length(dst) > 255: ABORT
;;   uniform_bytes = expand_message(msg_octets, dst, expand_len)
;;   RETURN OS2IP(uniform_bytes) mod r
;; expand_message's own ABORT (BBS-15 §4.2.2: "In that case, hash_to_scalar MUST also
;; ABORT") is propagated; with expand_len = 48 it cannot occur once Length(dst) <= 255.
(defun mm-hash-to-scalar (msg-octets dst)
  (if (> (len dst) 255)
      :abort
    (let ((uniform-bytes (mm-expand-message-xmd msg-octets dst *mm-expand-len*)))
      (if (eq uniform-bytes :abort)
          :abort
        (mod (mm-os2ip uniform-bytes) *mm-r*)))))

(defthm mm-hash-to-scalar-abort
  (equal (equal (mm-hash-to-scalar msg dst) :abort)
         (> (len dst) 255)))

(defthm mm-hash-to-scalar-when-long-dst
  (implies (> (len dst) 255)
           (equal (mm-hash-to-scalar msg dst) :abort)))

;; A hash_to_scalar output is a canonical scalar (A.6.1.4) unless it aborts.
(defthm mm-hash-to-scalar-range
  (implies (<= (len dst) 255)
           (and (natp (mm-hash-to-scalar msg dst))
                (< (mm-hash-to-scalar msg dst) *mm-r*)))
  :rule-classes ((:rewrite :corollary
                  (implies (<= (len dst) 255)
                           (natp (mm-hash-to-scalar msg dst))))
                 (:rewrite :corollary
                  (implies (<= (len dst) 255)
                           (integerp (mm-hash-to-scalar msg dst))))
                 (:linear :corollary
                  (implies (<= (len dst) 255)
                           (<= 0 (mm-hash-to-scalar msg dst))))
                 (:linear :corollary
                  (implies (<= (len dst) 255)
                           (< (mm-hash-to-scalar msg dst) *mm-r*)))))

(defthm mm-hash-to-scalar-type
  (or (natp (mm-hash-to-scalar msg dst))
      (equal (mm-hash-to-scalar msg dst) :abort))
  :rule-classes ((:type-prescription :typed-term (mm-hash-to-scalar msg dst))))

(defthm mm-hash-to-scalar-not-invalid
  (not (equal (mm-hash-to-scalar msg dst) :invalid)))

(in-theory (disable mm-hash-to-scalar))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.1 (the presentation envelope): the notation and
; encodings of A.7.1.2 (u8, u16, u32, var8, var16, var32, SHA256, Tr, the readers) and the
; identifiers and limits of A.7.1.3. Definitions only.
;
; Representation (shared by every book of acl2/a7; that of ../../mm/hash.lisp):
;  - an octet string is a true list of naturals below 256 (mm-octetsp);
;  - INVALID, ABORT, VALID and NONE are the keywords :INVALID, :ABORT, :VALID and :NONE;
;  - a tuple of the text is a true list of its fields in the order the text lists them; the
;    text's named selectors (A.7.1.2: "The field names of the tuples of clause A.7 are also
;    used as named selectors") are accessor functions;
;  - Names (A.7.1.2) are octet strings; a quoted literal is its ASCII octets (mm-ascii).
;
; Failure propagation. A.7.1.2: "If an integer or a length does not fit in its field of 1, 2
; or 4 octets, these operations abort (ABORT)", and a caller of an aborting operation aborts
; (A.2.1). The model writes the text's concatenation `a || b || ...` as (a7-cat a b ...),
; which returns :ABORT if one of its parts is :ABORT, and otherwise :INVALID if one of its
; parts is :INVALID, and the concatenation otherwise. A part can be :INVALID only where a
; procedure's INVALID is passed on without a check (encode_schema's INVALID into Tr in
; credential_header and schema_digest for a schema that fails valid_schema). validate_request,
; issue and verify_credential check valid_schema before any of these, so no procedure of the
; text reaches that case; the model's functions are total and keep the propagation.

(in-package "ETSI-CD")

(include-book "../../mm/messages")

;; ---------------------------------------------------------------------------------------------
;; A.7.1.3, Table A.7.1.3-1: envelope identifiers (FRAMEWORK_ID = "ETSI-TS-119-476-2/BBS-CD/1"
;; = P, and each tag P/<use>)

(defconst *a7-framework-id* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1"))
(defconst *a7-dst-schema* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/schema"))
(defconst *a7-dst-hdr* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/credential-header"))
(defconst *a7-dst-ctx* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/request-context"))
(defconst *a7-dst-ph* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/presentation-header"))
(defconst *a7-dst-cstmt* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/credential-statement"))
(defconst *a7-dst-env* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/envelope-statement"))
;; MAGIC: "BCDP" followed by the octet 0x01 (5 octets).
(defconst *a7-magic* (append (mm-ascii "BCDP") (list 1)))

;; A.7.1.3, Table A.7.1.3-2: envelope limits
(defconst *a7-max-name-len* 64)
(defconst *a7-max-schema-attributes* 64)
(defconst *a7-max-messages* 128)
(defconst *a7-max-attr-len* 4096)
(defconst *a7-max-credentials* 8)
(defconst *a7-max-plugins* 16)
(defconst *a7-max-plugin-params* 1024)
(defconst *a7-max-plugin-id-len* 64)
(defconst *a7-max-audience-len* 1024)
(defconst *a7-min-nonce-len* 16)
(defconst *a7-max-nonce-len* 64)
(defconst *a7-max-bbs-proof* (expt 2 14))
(defconst *a7-max-plugin-proof* (expt 2 20))
(defconst *a7-max-presentation* (expt 2 22))

;; A.7.1.1: "The envelope uses the SHA-256 ciphersuite of clause A.5.1 and the api_id of
;; clause A.5.2" (the model's *mm-api-id*, ../../mm/hash.lisp).

;; ---------------------------------------------------------------------------------------------
;; Concatenation with failure propagation (see the header)

;; The first failure among XS, ABORT before INVALID; NIL if none.
(defun a7-fail-in (xs)
  (cond ((member-eq :abort xs) :abort)
        ((member-eq :invalid xs) :invalid)
        (t nil)))

(defun a7-append-all (xs)
  (if (endp xs)
      nil
    (append (car xs) (a7-append-all (cdr xs)))))

(defun a7-cat-list (xs)
  (let ((f (a7-fail-in xs)))
    (if f f (a7-append-all xs))))

;; (a7-cat a b ...) is the text's a || b || ...
(defmacro a7-cat (&rest xs)
  (list 'a7-cat-list (cons 'list xs)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.2: u8(x), u16(x), u32(x) are I2OSP(x, 1), I2OSP(x, 2), I2OSP(x, 4); "If an integer or a
;; length does not fit in its field of 1, 2 or 4 octets, these operations abort (ABORT)."

(defun a7-uint (x n)
  (if (and (natp x) (< x (expt 2 (* 8 n))))
      (mm-i2osp x n)
    :abort))

(defun a7-u8 (x) (a7-uint x 1))
(defun a7-u16 (x) (a7-uint x 2))
(defun a7-u32 (x) (a7-uint x 4))

;; var8(x), var16(x), var32(x) are u8(Length(x)) || x, u16(Length(x)) || x, u32(Length(x)) || x.
;; A failure value is passed on (it is not an octet string).
(defun a7-var8 (x) (if (mm-failp x) x (a7-cat (a7-u8 (len x)) x)))
(defun a7-var16 (x) (if (mm-failp x) x (a7-cat (a7-u16 (len x)) x)))
(defun a7-var32 (x) (if (mm-failp x) x (a7-cat (a7-u32 (len x)) x)))

;; SHA256(x), the 32-octet SHA-256 hash of the octet string x (NIST FIPS 180-4; Kestrel's
;; model, as in ../../mm/hash.lisp). A failure value is passed on.
(defun a7-sha256 (x)
  (if (mm-failp x) x (sha2::sha-256-bytes x)))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.2 Tr(dst, fields). FIELDS is a list of pairs (list label value).
;;
;;   IF Length(dst) < 1 OR Length(dst) > 255: ABORT
;;   t = u8(Length(dst)) || dst
;;   FOR i: (label, value) = fields[i]
;;     t = t || u8(Length(label)) || label || u32(Length(value)) || value
;;
;; A label of more than 255 octets or a value of 2^32 octets or more makes u8 or u32 abort
;; (A.7.1.2). The arguments are evaluated before Tr runs, so a field value
;; that is :ABORT ends the caller first (A.2.1); a value that is :INVALID is passed on (see the
;; header).

(defun a7-field-values (fields)
  (if (endp fields)
      nil
    (cons (cadr (car fields)) (a7-field-values (cdr fields)))))

(defun a7-tr-loop (fields)
  (if (endp fields)
      nil
    (let ((label (car (car fields)))
          (value (cadr (car fields))))
      (a7-cat (a7-u8 (len label)) label (a7-u32 (len value)) value
              (a7-tr-loop (cdr fields))))))

(defun a7-tr (dst fields)
  (let ((f (a7-fail-in (a7-field-values fields))))
    (cond (f f)
          ((or (< (len dst) 1) (> (len dst) 255)) :abort)
          (t (let ((rest (a7-tr-loop fields)))
               (if (eq rest :abort)
                   :abort
                 (a7-cat (a7-u8 (len dst)) dst rest)))))))

;; "Tr(dst; "l_1" = v_1, ..., "l_n" = v_n) is short for Tr(dst, (("l_1", v_1), ...,
;; ("l_n", v_n)))". (a7-tr* dst ("l_1" v_1) ... ("l_n" v_n)) expands to that call, each label
;; the ASCII octets of its literal ("Labels are ASCII").
(defun a7-tr*-fields (pairs)
  (if (atom pairs)
      nil
    (cons (list 'list (list 'mm-ascii (car (car pairs))) (cadr (car pairs)))
          (a7-tr*-fields (cdr pairs)))))

(defmacro a7-tr* (dst &rest pairs)
  (list 'a7-tr dst (cons 'list (a7-tr*-fields pairs))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.2 readers. "The parsing procedures of clause A.7 read an octet string b from a position
;; o, which starts at 0". The model represents the state (b, o) by the unread suffix
;; REST = b[o..Length(b)-1]: read(n) is (take n rest) and adding n to o is (nthcdr n rest).
;; Each reader returns (mv value rest); value is :INVALID where the text returns INVALID (the
;; rest is then unchanged and unused: "A parsing procedure that receives INVALID from one of
;; these reads returns INVALID").

;; read(n): b[o..o+n-1], or INVALID if o + n > Length(b).
(defun a7-read (n rest)
  (if (or (not (natp n)) (> n (len rest)))
      (mv :invalid rest)
    (mv (take n rest) (nthcdr n rest))))

;; read_u8(), read_u16(), read_u32(): OS2IP(read(1)), OS2IP(read(2)), OS2IP(read(4)).
(defun a7-read-uint (n rest)
  (mv-let (x rest2)
    (a7-read n rest)
    (if (eq x :invalid)
        (mv :invalid rest)
      (mv (mm-os2ip x) rest2))))

(defun a7-read-u8 (rest) (a7-read-uint 1 rest))
(defun a7-read-u16 (rest) (a7-read-uint 2 rest))
(defun a7-read-u32 (rest) (a7-read-uint 4 rest))

;; read_var8(max), read_var16(max), read_var32(max): a length n read with read_u8(),
;; read_u16() or read_u32(); INVALID if n > max; otherwise read(n).
(defun a7-read-var (lenlen max rest)
  (mv-let (n rest2)
    (a7-read-uint lenlen rest)
    (if (or (eq n :invalid) (> n max))
        (mv :invalid rest)
      (mv-let (x rest3)
        (a7-read n rest2)
        (if (eq x :invalid)
            (mv :invalid rest)
          (mv x rest3))))))

(defun a7-read-var8 (max rest) (a7-read-var 1 max rest))
(defun a7-read-var16 (max rest) (a7-read-var 2 max rest))
(defun a7-read-var32 (max rest) (a7-read-var 4 max rest))

;; at_end(): TRUE if o == Length(b).
(defun a7-at-end (rest)
  (endp rest))

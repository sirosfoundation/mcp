; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; EV-C, part 1: parse_presentation inverts encode_presentation (Annex A
; clause A.7.1.10) on the presentations that present builds: the round trip of the presentation
; encoding that EV-C's proof uses. Part 2 is completeness.lisp.
;
; Theorem: ev-parse-encode-presentation. If encode_presentation(disclosed_values, bbs_proofs,
; plugin_ids, plugin_proofs) returns octets (not INVALID or ABORT), and for every credential k
; the disclosed values are octet strings of at most MAX_ATTR_LEN octets, as many as d_idx of
; message_indexes(request, k, issuers[k].schema), the BBS proof is an octet string of at most
; MAX_BBS_PROOF octets that octets_to_proof accepts with N and Length(commitments) equal to
; Length(c_idx), and for every plugin entry the plugin_id is the entry's (at most
; MAX_PLUGIN_ID_LEN octets) and the plugin proof an octet string of at most MAX_PLUGIN_PROOF
; octets, with as many credentials as request.credentials and issuers and as many plugin proofs
; as request.plugins, then parse_presentation(presentation, issuers, request) returns
; ((disclosed_values[k], bbs_proofs[k], octets_to_proof(bbs_proofs[k]).commitments) for each k,
; plugin_proofs).

(in-package "ETSI-CD")

(include-book "views")
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(local (in-theory (disable a7-cat-list a7-fail-in mm-failp a7-var8 a7-var16 a7-var32 a7-uint
                           mm-octetsp)))

;; =============================================================================================
;; The readers of A.7.1.2 on encodings
;; =============================================================================================

(local
 (defthm ev-read-of-append
   (implies (equal n (len x))
            (equal (a7-read n (append x rest))
                   (list (true-list-fix x) rest)))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm ev-read-uint-of-i2osp
   (implies (and (natp n) (natp v) (< v (expt 2 (* 8 n))))
            (equal (a7-read-uint n (append (mm-i2osp v n) rest))
                   (list v rest)))
   :hints (("Goal" :in-theory (e/d (a7-read-uint) (mm-i2osp))))))

(local
 (defthm ev-read-var-of-encoding
   (implies (and (posp lenlen)
                 (< (len x) (expt 2 (* 8 lenlen)))
                 (<= (len x) max))
            (equal (a7-read-var lenlen max (append (mm-i2osp (len x) lenlen)
                                                   (append x rest)))
                   (list (true-list-fix x) rest)))
   :hints (("Goal" :in-theory (e/d (a7-read-var) (mm-i2osp a7-read-uint))))))

(local
 (defthm ev-read-var-of-encoding-tlf
   (implies (and (posp lenlen)
                 (< (len x) (expt 2 (* 8 lenlen)))
                 (<= (len x) max))
            (equal (a7-read-var lenlen max (append (mm-i2osp (len x) lenlen)
                                                   (append (true-list-fix x) rest)))
                   (list (true-list-fix x) rest)))
   :hints (("Goal" :use (:instance ev-read-var-of-encoding (x (true-list-fix x)))
            :in-theory (disable ev-read-var-of-encoding)))))

(local
 (defthm ev-failp-of-var32
   (iff (mm-failp (a7-var32 x)) (or (mm-failp x) (<= 4294967296 (len x))))
   :hints (("Goal" :in-theory (enable a7-var32 a7-u32 a7-uint)))))

(local
 (defthm ev-var32-ok
   (implies (and (not (mm-failp x)) (< (len x) 4294967296))
            (equal (a7-var32 x) (append (mm-i2osp (len x) 4) (true-list-fix x))))
   :hints (("Goal" :in-theory (enable a7-var32 a7-u32 a7-uint)))))

(local
 (defthm ev-failp-when-octetsp-2
   (implies (mm-octetsp x) (not (mm-failp x)))))

;; =============================================================================================
;; The disclosed values of one credential
;; =============================================================================================

;; Disclosed values as encode_presentation writes and parse_presentation reads them: octet
;; strings of at most MAX_ATTR_LEN octets.
(defun ev-values-ok (vs)
  (if (atom vs)
      (null vs)
    (and (mm-octetsp (car vs))
         (<= (len (car vs)) *a7-max-attr-len*)
         (ev-values-ok (cdr vs)))))

(local
 (defthm ev-encode-var32s-ok
   (implies (ev-values-ok vs)
            (and (not (mm-failp (a7-encode-var32s vs)))
                 (true-listp (a7-encode-var32s vs))))))

(local
 (defthm ev-parse-disclosed-of-encode
   (implies (ev-values-ok vs)
            (equal (a7-parse-disclosed (len vs) (append (a7-encode-var32s vs) rest))
                   (list vs rest)))
   :hints (("Goal" :induct (a7-encode-var32s vs)
            :in-theory (enable a7-read-var32)))))

;; =============================================================================================
;; The credential parts
;; =============================================================================================

;; The parsed credentials: (disclosed_values[k], bbs_proofs[k], octets_to_proof(bbs_proofs[k])
;; .commitments).
(defun ev-pcs-of (dvs bps)
  (if (endp bps)
      nil
    (cons (list (car dvs) (car bps) (nth 8 (octets-to-proof (car bps))))
          (ev-pcs-of (cdr dvs) (cdr bps)))))

;; The conditions of the round trip, per credential k (from position K over ISSUERS).
(defun ev-cparts-ok (k issuers request dvs bps)
  (declare (xargs :measure (acl2-count issuers)))
  (if (endp issuers)
      (null bps)
    (let* ((mi (a7-message-indexes request k (a7-ip-schema (car issuers))))
           (dv (car dvs))
           (bp (car bps))
           (pr (octets-to-proof bp)))
      (and (consp bps)
           (ev-values-ok dv)
           (equal (len dv) (len (nth 1 mi)))
           (< (len dv) 65536)
           (mm-octetsp bp)
           (<= (len bp) *a7-max-bbs-proof*)
           (not (equal pr :invalid))
           (equal (nth 7 pr) (len (nth 0 mi)))
           (equal (len (nth 8 pr)) (len (nth 0 mi)))
           (ev-cparts-ok (+ 1 k) (cdr issuers) request (cdr dvs) (cdr bps))))))

(local
 (defthm ev-encode-credential-parts-ok
   (implies (ev-cparts-ok k issuers request dvs bps)
            (and (not (mm-failp (a7-encode-credential-parts dvs bps)))
                 (true-listp (a7-encode-credential-parts dvs bps))))
   :hints (("Goal" :in-theory (enable a7-u16 a7-u8)))))

(local
 (defthm ev-encode-credential-parts-atom
   (implies (not (consp bps))
            (equal (a7-encode-credential-parts dvs bps) nil))))

(local
 (defthm ev-pcs-of-atom
   (implies (not (consp bps))
            (equal (ev-pcs-of dvs bps) nil))))

(local
 (defun ev-cp-ind (k issuers dvs bps rest)
   (declare (xargs :measure (acl2-count issuers)))
   (if (endp issuers)
       (list k dvs bps rest)
     (ev-cp-ind (+ 1 k) (cdr issuers) (cdr dvs) (cdr bps) rest))))

(local
 (defthm ev-parse-credentials-of-encode
   (implies (ev-cparts-ok k issuers request dvs bps)
            (equal (a7-parse-credentials k issuers request
                                         (append (a7-encode-credential-parts dvs bps) rest))
                   (list (ev-pcs-of dvs bps) rest)))
   :hints (("Goal" :induct (ev-cp-ind k issuers dvs bps rest)
            :expand ((ev-cparts-ok k issuers request dvs bps)
                     (a7-encode-credential-parts dvs bps)
                     (ev-pcs-of dvs bps))
            :in-theory (e/d (a7-read-u16 a7-read-var32 a7-u16 a7-u8)
                            (octets-to-proof a7-message-indexes ev-cparts-ok
                                             a7-encode-credential-parts ev-pcs-of))))))

;; =============================================================================================
;; The plugin parts
;; =============================================================================================

(defun ev-pparts-ok (pes ids pps)
  (if (endp pes)
      (null pps)
    (and (consp pps)
         (equal (car ids) (a7-pe-plugin-id (car pes)))
         (mm-octetsp (car ids))
         (<= (len (car ids)) *a7-max-plugin-id-len*)
         (mm-octetsp (car pps))
         (<= (len (car pps)) *a7-max-plugin-proof*)
         (ev-pparts-ok (cdr pes) (cdr ids) (cdr pps)))))

(local
 (defthm ev-encode-plugin-parts-ok
   (implies (ev-pparts-ok pes ids pps)
            (and (not (mm-failp (a7-encode-plugin-parts ids pps)))
                 (true-listp (a7-encode-plugin-parts ids pps))))))

(local
 (defthm ev-parse-plugin-proofs-of-encode
   (implies (ev-pparts-ok pes ids pps)
            (equal (a7-parse-plugin-proofs pes (append (a7-encode-plugin-parts ids pps) rest))
                   (list pps rest)))
   :hints (("Goal" :induct (ev-pparts-ok pes ids pps)
            :in-theory (enable a7-read-var8 a7-read-var32)))))

(local
 (defthm ev-parse-plugin-proofs-of-encode-nil
   (implies (ev-pparts-ok pes ids pps)
            (equal (a7-parse-plugin-proofs pes (a7-encode-plugin-parts ids pps))
                   (list pps nil)))
   :hints (("Goal" :use (:instance ev-parse-plugin-proofs-of-encode (rest nil))
            :in-theory (disable ev-parse-plugin-proofs-of-encode a7-parse-plugin-proofs)))))

(local
 (defthm ev-len-when-pparts-ok
   (implies (ev-pparts-ok pes ids pps)
            (equal (len pps) (len pes)))))

(local
 (defthm ev-len-when-cparts-ok
   (implies (ev-cparts-ok k issuers request dvs bps)
            (equal (len bps) (len issuers)))))

;; =============================================================================================
;; The presentation
;; =============================================================================================

(defthm ev-parse-encode-presentation
  (let ((pres (a7-encode-presentation dvs bps ids pps)))
    (implies (and (not (mm-failp pres))
                  (ev-cparts-ok 0 issuers request dvs bps)
                  (ev-pparts-ok (a7-req-plugins request) ids pps)
                  (equal (len issuers) (len (a7-req-credentials request))))
             (equal (a7-parse-presentation pres issuers request)
                    (list (ev-pcs-of dvs bps) pps))))
  :hints (("Goal" :in-theory (e/d (a7-u8 a7-read-u8)
                                  (a7-parse-credentials a7-parse-plugin-proofs
                                   a7-encode-credential-parts a7-encode-plugin-parts
                                   ev-cparts-ok ev-pparts-ok)))))

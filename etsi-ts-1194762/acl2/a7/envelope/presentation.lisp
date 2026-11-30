; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.1.10 (presentation encoding): encode_presentation
; and parse_presentation. Definitions only. octets_to_proof is
; A.6.2.4.6's (CD-5's model, ../../etsi/proof-encoding.lisp): a parsed proof is the 11-tuple
; (A_bar, B_bar, D, e_hat, r1_hat, r3_hat, m_hats, N, commitments, s_hats, challenge), so
; proof.N is its element 7 and proof.commitments its element 8.

(in-package "ETSI-CD")

(include-book "statements")
(include-book "../../etsi/proof-encoding")

;; ---------------------------------------------------------------------------------------------
;; A.7.1.10 encode_presentation(disclosed_values, bbs_proofs, plugin_ids, plugin_proofs)
;;
;;   out = MAGIC || u8(Length(bbs_proofs))
;;   FOR k: out = out || u16(Length(disclosed_values[k]))
;;          FOR d: out = out || var32(disclosed_values[k][d])
;;          out = out || var32(bbs_proofs[k])
;;   out = out || u8(Length(plugin_proofs))
;;   FOR p: out = out || var8(plugin_ids[p]) || var32(plugin_proofs[p])
;;   IF Length(out) > MAX_PRESENTATION: RETURN INVALID
;;   RETURN out

(defun a7-encode-var32s (xs)
  (if (endp xs)
      nil
    (a7-cat (a7-var32 (car xs)) (a7-encode-var32s (cdr xs)))))

(defun a7-encode-credential-parts (disclosed-values bbs-proofs)
  (if (endp bbs-proofs)
      nil
    (a7-cat (a7-u16 (len (car disclosed-values)))
            (a7-encode-var32s (car disclosed-values))
            (a7-var32 (car bbs-proofs))
            (a7-encode-credential-parts (cdr disclosed-values) (cdr bbs-proofs)))))

(defun a7-encode-plugin-parts (plugin-ids plugin-proofs)
  (if (endp plugin-proofs)
      nil
    (a7-cat (a7-var8 (car plugin-ids)) (a7-var32 (car plugin-proofs))
            (a7-encode-plugin-parts (cdr plugin-ids) (cdr plugin-proofs)))))

(defun a7-encode-presentation (disclosed-values bbs-proofs plugin-ids plugin-proofs)
  (let ((out (a7-cat *a7-magic* (a7-u8 (len bbs-proofs))
                     (a7-encode-credential-parts disclosed-values bbs-proofs)
                     (a7-u8 (len plugin-proofs))
                     (a7-encode-plugin-parts plugin-ids plugin-proofs))))
    (cond ((mm-failp out) out)
          ((> (len out) *a7-max-presentation*) :invalid)
          (t out))))

;; ---------------------------------------------------------------------------------------------
;; A.7.1.10 parse_presentation(presentation, issuers, request), with the readers of A.7.1.2
;;
;;   IF Length(presentation) > MAX_PRESENTATION: RETURN INVALID
;;   IF read(5) != MAGIC: RETURN INVALID
;;   n_c = read_u8()
;;   IF n_c != Length(request.credentials) OR n_c != Length(issuers): RETURN INVALID
;;   FOR k IN 0 UP TO n_c - 1
;;     (c_idx, d_idx) = message_indexes(request, k, issuers[k].schema)
;;     n_d = read_u16(); IF n_d != Length(d_idx): RETURN INVALID
;;     disclosed = (); FOR d: disclosed.append(read_var32(MAX_ATTR_LEN))
;;     bbs_proof = read_var32(MAX_BBS_PROOF)
;;     proof = octets_to_proof(bbs_proof)
;;     IF proof is INVALID OR proof.N != Length(c_idx): RETURN INVALID
;;     parsed_credentials.append((disclosed, bbs_proof, proof.commitments))
;;   n_p = read_u8(); IF n_p != Length(request.plugins): RETURN INVALID
;;   FOR p: IF read_var8(MAX_PLUGIN_ID_LEN) != request.plugins[p].plugin_id: RETURN INVALID
;;          plugin_proofs.append(read_var32(MAX_PLUGIN_PROOF))
;;   IF NOT at_end(): RETURN INVALID
;;   RETURN (parsed_credentials, plugin_proofs)
;;
;; Each loop returns (values rest) or :INVALID ("A parsing procedure that receives INVALID from
;; one of these reads returns INVALID"). The text does not compare Length(proof.commitments)
;; with Length(c_idx): octets_to_proof returns exactly N commitments (CD-5's cd5-decode-valid),
;; and N is compared.

(defun a7-parse-disclosed (n rest)
  (declare (xargs :measure (nfix n)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (zp n)
      (list nil rest)
    (mv-let (x rest1)
      (a7-read-var32 *a7-max-attr-len* rest)
      (if (eq x :invalid)
          :invalid
        (let ((more (a7-parse-disclosed (- n 1) rest1)))
          (if (eq more :invalid)
              :invalid
            (list (cons x (car more)) (cadr more))))))))

;; The FOR k loop, from k = K for the issuers ISSUERS = issuers[k..n_c-1].
(defun a7-parse-credentials (k issuers request rest)
  (declare (xargs :measure (acl2-count issuers)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp issuers)
      (list nil rest)
    (let* ((indexes (a7-message-indexes request k (a7-ip-schema (car issuers))))
           (c-idx (nth 0 indexes))
           (d-idx (nth 1 indexes)))
      (mv-let (n-d rest1)
        (a7-read-u16 rest)
        (if (or (eq n-d :invalid) (not (equal n-d (len d-idx))))
            :invalid
          (let ((disc (a7-parse-disclosed n-d rest1)))
            (if (eq disc :invalid)
                :invalid
              (mv-let (bbs-proof rest2)
                (a7-read-var32 *a7-max-bbs-proof* (cadr disc))
                (if (eq bbs-proof :invalid)
                    :invalid
                  (let ((proof (octets-to-proof bbs-proof)))
                    (if (or (eq proof :invalid)
                            (not (equal (nth 7 proof) (len c-idx))))
                        :invalid
                      (let ((more (a7-parse-credentials (+ 1 k) (cdr issuers) request rest2)))
                        (if (eq more :invalid)
                            :invalid
                          (list (cons (list (car disc) bbs-proof (nth 8 proof)) (car more))
                                (cadr more)))))))))))))))

;; The FOR p loop over the plugin entries PES = request.plugins[p..n_p-1].
(defun a7-parse-plugin-proofs (pes rest)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes)
      (list nil rest)
    (mv-let (id rest1)
      (a7-read-var8 *a7-max-plugin-id-len* rest)
      (if (not (equal id (a7-pe-plugin-id (car pes))))       ; covers id = INVALID
          :invalid
        (mv-let (proof rest2)
          (a7-read-var32 *a7-max-plugin-proof* rest1)
          (if (eq proof :invalid)
              :invalid
            (let ((more (a7-parse-plugin-proofs (cdr pes) rest2)))
              (if (eq more :invalid)
                  :invalid
                (list (cons proof (car more)) (cadr more))))))))))

(defun a7-parse-presentation (presentation issuers request)
  (if (> (len presentation) *a7-max-presentation*)
      :invalid
    (mv-let (magic rest)
      (a7-read 5 presentation)
      (if (not (equal magic *a7-magic*))
          :invalid
        (mv-let (n-c rest)
          (a7-read-u8 rest)
          (if (or (eq n-c :invalid)
                  (not (equal n-c (len (a7-req-credentials request))))
                  (not (equal n-c (len issuers))))
              :invalid
            (let ((creds (a7-parse-credentials 0 issuers request rest)))
              (if (eq creds :invalid)
                  :invalid
                (mv-let (n-p rest)
                  (a7-read-u8 (cadr creds))
                  (if (or (eq n-p :invalid)
                          (not (equal n-p (len (a7-req-plugins request)))))
                      :invalid
                    (let ((pps (a7-parse-plugin-proofs (a7-req-plugins request) rest)))
                      (cond ((eq pps :invalid) :invalid)
                            ((not (a7-at-end (cadr pps))) :invalid)
                            (t (list (car creds) (car pps)))))))))))))))

;; parsed_credentials[k] = (disclosed, bbs_proof, commitments).
(defun a7-pc-disclosed (pc) (nth 0 pc))
(defun a7-pc-bbs-proof (pc) (nth 1 pc))
(defun a7-pc-commitments (pc) (nth 2 pc))

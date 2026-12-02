; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Date range and pseudonym have separate XMD keys but use the same SHA-256
; call on equal envelope octets. Expose that shared digest in the actual
; transcribed challenge frames, beside the device's separate message digest.

(in-package "ETSI-CD")

(include-book "oracle-transcripts")
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "kestrel/lists-light/true-list-fix" :dir :system))

(defun ep-scalar-challenge-env-field (frame)
  (cadr (nth 4 (cadr (ev-parse-tr frame)))))

(local
 (defthm ep-normal-field-value-at-index
   (implies (natp i)
            (equal (cadr (nth i (ev-normal-fields fields)))
                   (true-list-fix (cadr (nth i fields)))))
   :hints (("Goal" :induct (nth i fields)
                   :in-theory (union-theories (theory 'ground-zero)
                                              '(ev-normal-fields nth true-list-fix))))))


(local
 (defthm ep-scalar-challenge-env-field-of-tr
   (implies (not (mm-failp (a7-tr dst fields)))
            (equal (ep-scalar-challenge-env-field (a7-tr dst fields))
                   (true-list-fix (cadr (nth 4 fields)))))
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                                              '(ep-scalar-challenge-env-field ev-parse-tr-of-tr
                                                ep-normal-field-value-at-index))))))

(local
 (defthm ep-successful-env-digest-true-listp
   (implies (not (mm-failp (a7-ec-env ec)))
            (true-listp (a7-env-digest ec)))
   :hints (("Goal" :in-theory (enable a7-env-digest a7-sha256 sha2::sha-256-bytes sha2::sha-256)))))

(defthm ep-date-scalar-challenge-env-digest
  (let* ((frame (rp-challenge-input *dr-instance* binding ds as bs))
         (ec (rp-binding-env-context binding))
         (env (a7-ec-env ec)))
    (implies (and (not (mm-failp frame)) (not (mm-failp env)))
             (equal (ep-scalar-challenge-env-field frame) (a7-sha256 env))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-successful-env-digest-true-listp
                            (ec (rp-binding-env-context binding))))
           :in-theory (union-theories (theory 'ground-zero)
                                      '(rp-challenge-input a7-env-digest ep-scalar-challenge-env-field-of-tr
                                        acl2::true-list-fix-when-true-listp)))))

(defthm ep-pseudonym-scalar-challenge-env-digest
  (let* ((frame (pm-challenge-input ec name params ds nym t1 t2))
         (env (a7-ec-env ec)))
    (implies (and (not (mm-failp frame)) (not (mm-failp env)))
             (equal (ep-scalar-challenge-env-field frame) (a7-sha256 env))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-successful-env-digest-true-listp)
           :in-theory (union-theories (theory 'ground-zero)
                                      '(pm-challenge-input a7-env-digest ep-scalar-challenge-env-field-of-tr
                                        acl2::true-list-fix-when-true-listp)))))

;; Equal ENV octets intentionally reuse the same SHA-256 address even when
;; plugin indices and challenge inputs differ. Equality of the fields for
;; distinct ENV octets instead witnesses a collision at those exact octets.
(defthm ep-date-pseudonym-env-fields-agree-exactly-on-digest
  (let* ((date (rp-challenge-input *dr-instance* binding ds as bs))
         (nym-frame (pm-challenge-input ec name params nym-ds nym t1 t2))
         (date-env (a7-ec-env (rp-binding-env-context binding)))
         (nym-env (a7-ec-env ec)))
    (implies (and (not (mm-failp date)) (not (mm-failp nym-frame))
                  (not (mm-failp date-env)) (not (mm-failp nym-env)))
             (equal (equal (ep-scalar-challenge-env-field date)
                           (ep-scalar-challenge-env-field nym-frame))
                    (equal (a7-sha256 date-env) (a7-sha256 nym-env)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-date-scalar-challenge-env-digest
                         (:instance ep-pseudonym-scalar-challenge-env-digest (ds nym-ds)))
                  :in-theory (theory 'minimal-theory))))

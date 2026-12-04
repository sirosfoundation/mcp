; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-envelope-rows")

(local
 (defun ep-tr-values-fit-p (fields)
   (if (endp fields) t
     (and (< (len (cadr (car fields))) (expt 2 32))
          (ep-tr-values-fit-p (cdr fields))))))

(local
 (defthm ep-successful-tr-loop-values-fit
   (implies (not (mm-failp (a7-tr-loop fields)))
            (ep-tr-values-fit-p fields))
   :hints (("Goal" :induct (a7-tr-loop fields)
            :in-theory (union-theories (theory 'ground-zero)
                        '(a7-tr-loop ep-tr-values-fit-p a7-cat-list a7-fail-in
                          member-equal mm-failp a7-u32 a7-uint (:type-prescription len)))))))

(local
 (defthm ep-successful-tr-values-fit
   (implies (not (mm-failp (a7-tr label fields)))
            (ep-tr-values-fit-p fields))
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                             '(a7-tr a7-cat-list a7-fail-in member-equal mm-failp
                               ep-successful-tr-loop-values-fit))))))

(defun ep-credential-frames-fit-p (frames)
  (if (endp frames) t
    (and (< (len (car frames)) (expt 2 32))
         (ep-credential-frames-fit-p (cdr frames)))))

(defthm ep-credential-frame-value-width-at
  (implies (and (ep-credential-frames-fit-p frames) (natp k) (< k (len frames)))
           (< (len (nth k frames)) (expt 2 32)))
  :rule-classes nil
  :hints (("Goal" :induct (nth k frames)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-credential-frames-fit-p natp nth len)))))

(local
 (defthm ep-envelope-fit-credential-fields
   (equal (ep-tr-values-fit-p (a7-credential-fields frames))
          (ep-credential-frames-fit-p frames))
   :hints (("Goal" :induct (a7-credential-fields frames)
            :in-theory (union-theories (theory 'ground-zero)
              '(a7-credential-fields ep-tr-values-fit-p ep-credential-frames-fit-p))))))

(local
 (defthm ep-successful-envelope-values-fit
   (implies (not (mm-failp (a7-envelope-statement context frames)))
            (and (< (len context) (expt 2 32)) (ep-credential-frames-fit-p frames)))
   :hints (("Goal" :use (:instance ep-successful-tr-values-fit
                                  (label *a7-dst-env*) (fields (ev-env-fields context frames)))
            :in-theory (union-theories (theory 'ground-zero)
                        '(ev-env-is-tr ev-env-fields ep-tr-values-fit-p ep-envelope-fit-credential-fields))))))

;; The envelope frames the request context and all credential statements as
;; u32-length values. Acceptance gives exactly these bounds for readback.
(defthm ep-public-accepted-envelope-value-widths
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (frames (ep-public-verifier-cstmts sha 0 issuers (nth 0 parsed) request)))
    (implies (ep-public-presentation-accepts sha shake registry issuers request presentation)
             (and (< (len (a7-request-context request)) (expt 2 32))
                  (ep-credential-frames-fit-p frames))))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-successful-envelope-values-fit
                                  (context (a7-request-context request))
                                  (frames (ep-public-verifier-cstmts sha 0 issuers
                                          (nth 0 (a7-parse-presentation presentation issuers request)) request)))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-public-verifier-statements mm-failp)))))

; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-full-reader")

(defun ep-public-other-bbs-ok (sha issuers request parsed ph n selected)
  (if (zp n)
      t
    (and (ep-public-other-bbs-ok sha issuers request parsed ph (1- n) selected)
         (or (equal selected (1- n))
             (ep-public-bbs-at sha issuers request parsed ph (1- n))))))

(defthm ep-public-bbs-others-if-unselected
  (implies (and (natp n) (natp selected) (<= n selected))
           (equal (ep-public-other-bbs-ok sha issuers request parsed ph n selected)
                  (ep-public-all-bbs sha issuers request parsed ph n)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-other-bbs-ok sha issuers request parsed ph n selected)
                  :in-theory (union-theories (theory 'ground-zero) '(ep-public-other-bbs-ok ep-public-all-bbs)))))

(defthm ep-public-bbs-factors-at-selected
  (implies (and (natp n) (natp selected) (< selected n))
           (iff (ep-public-all-bbs sha issuers request parsed ph n)
                (and (ep-public-bbs-at sha issuers request parsed ph selected)
                     (ep-public-other-bbs-ok sha issuers request parsed ph n selected))))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-other-bbs-ok sha issuers request parsed ph n selected)
                  :in-theory (union-theories (theory 'ground-zero) '(ep-public-other-bbs-ok ep-public-all-bbs)))
          ("Subgoal *1/2" :use (:instance ep-public-bbs-others-if-unselected (n (1- n))))))

(defun ep-public-other-plugins-ok (sha shake request parsed statements n selected)
  (if (zp n)
      t
    (and (ep-public-other-plugins-ok sha shake request parsed statements (1- n) selected)
         (or (equal selected (1- n))
             (ep-public-plugin-at sha shake request parsed statements (1- n))))))

(defthm ep-public-plugin-others-if-unselected
  (implies (and (natp n) (natp selected) (<= n selected))
           (equal (ep-public-other-plugins-ok sha shake request parsed statements n selected)
                  (ep-public-all-plugins sha shake request parsed statements n)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-other-plugins-ok sha shake request parsed statements n selected)
                  :in-theory (union-theories (theory 'ground-zero) '(ep-public-other-plugins-ok ep-public-all-plugins)))))

(defthm ep-public-plugins-factor-at-selected
  (implies (and (natp n) (natp selected) (< selected n))
           (iff (ep-public-all-plugins sha shake request parsed statements n)
                (and (ep-public-plugin-at sha shake request parsed statements selected)
                     (ep-public-other-plugins-ok sha shake request parsed statements n selected))))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-other-plugins-ok sha shake request parsed statements n selected)
                  :in-theory (union-theories (theory 'ground-zero) '(ep-public-other-plugins-ok ep-public-all-plugins)))
          ("Subgoal *1/2" :use (:instance ep-public-plugin-others-if-unselected (n (1- n))))))

;; Preserve all non-selected vetoes, the common request and wire
;; checks, and the original full envelope in the selected device view.
(defun ep-public-full-reader-remaining-checks (sha shake registry issuers request presentation p)
  (and (ep-public-device-slot-registered-p issuers request p)
       (let* ((parsed (a7-parse-presentation presentation issuers request))
              (ph (a7-presentation-header request))
              (statements (ep-public-verifier-statements sha issuers request parsed))
              (plugins (a7-req-plugins request))
              (credential (a7-pe-credential (nth p plugins))))
         (and (eq (ep-public-validate-request sha request issuers) :valid)
              (not (mm-failp (ep-envelope-check-entries registry issuers plugins)))
              (not (eq parsed :invalid))
              (not (mm-failp ph))
              (not (mm-failp statements))
              (ep-public-other-bbs-ok sha issuers request parsed ph (len issuers) credential)
              (ep-public-other-plugins-ok sha shake request parsed statements (len plugins) p)))))

(defun ep-public-full-reader-selected-checks (sha shake issuers request presentation p)
  (and (ep-public-device-slot-registered-p issuers request p)
       (let* ((parsed (a7-parse-presentation presentation issuers request))
              (ph (a7-presentation-header request))
              (statements (ep-public-verifier-statements sha issuers request parsed))
              (credential (a7-pe-credential (nth p (a7-req-plugins request)))))
         (and (ep-public-bbs-at sha issuers request parsed ph credential)
              (ep-public-plugin-at sha shake request parsed statements p)))))

(defthm ep-public-full-reader-acceptance-factors
  (iff (and (ep-public-device-slot-registered-p issuers request p)
            (ep-public-presentation-accepts sha shake registry issuers request presentation))
       (and (ep-public-full-reader-remaining-checks sha shake registry issuers request presentation p)
            (ep-public-full-reader-selected-checks sha shake issuers request presentation p)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-public-bbs-factors-at-selected
                          (n (len issuers)) (selected (a7-pe-credential (nth p (a7-req-plugins request))))
                          (parsed (a7-parse-presentation presentation issuers request))
                          (ph (a7-presentation-header request)))
                        (:instance ep-public-plugins-factor-at-selected
                          (n (len (a7-req-plugins request))) (selected p)
                          (parsed (a7-parse-presentation presentation issuers request))
                          (statements (ep-public-verifier-statements sha issuers request
                                        (a7-parse-presentation presentation issuers request)))))
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-public-device-slot-registered-p ep-public-presentation-accepts
                               ep-public-full-reader-selected-checks ep-public-full-reader-remaining-checks
                               natp (:type-prescription len))))))

;; Both branches apply to the same tables, request, issuer and payload.
;; The selected read returns the original unsigned device message.
(defun ep-public-full-reader-selected (sha shake issuers request presentation p)
  (if (ep-public-full-reader-selected-checks sha shake issuers request presentation p)
      (ep-check-public-device-operands
       (ep-prepare-public-device-operands sha shake issuers request presentation p))
    :invalid))

(defthm ep-public-full-reader-factor
  (equal (ep-public-full-reader sha shake registry issuers request presentation p)
         (if (ep-public-full-reader-remaining-checks sha shake registry issuers request presentation p)
             (ep-public-full-reader-selected sha shake issuers request presentation p)
           :invalid))
  :rule-classes nil
  :hints (("Goal" :use ep-public-full-reader-acceptance-factors
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-public-full-reader ep-public-full-reader-selected)))))

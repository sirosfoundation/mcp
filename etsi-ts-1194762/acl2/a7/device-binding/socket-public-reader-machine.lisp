; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-full-read-support")

;; The memo alist records replies obtained from the corresponding public
;; table. Tagged SHA and SHAKE batches are always kept separate.
(defun ep-source-snapshot-consistent-p (cache source)
  (if (endp cache)
      (equal cache nil)
    (and (consp (car cache))
         (equal (car cache) (ep-read-cell (caar cache) source))
         (ep-source-snapshot-consistent-p (cdr cache) source))))

(defthm ep-source-consistent-append
  (implies (and (ep-source-snapshot-consistent-p first source)
                (ep-source-snapshot-consistent-p rest source))
           (ep-source-snapshot-consistent-p (append first rest) source))
  :hints (("Goal" :induct (ep-source-snapshot-consistent-p first source)
                  :in-theory (enable ep-source-snapshot-consistent-p))))

(local (defthm ep-source-assoc-key
  (implies (consp (assoc-equal key source))
           (equal (car (assoc-equal key source)) key))
  :hints (("Goal" :induct (assoc-equal key source)))))

(defthm ep-source-consistent-retained-cells
  (ep-source-snapshot-consistent-p (ep-retain-read-cells keys source) source)
  :hints (("Goal" :induct (ep-retain-read-cells keys source)
                  :in-theory (enable ep-retain-read-cells ep-source-snapshot-consistent-p ep-read-cell))))

(defthm ep-source-known-cell-agrees
  (implies (and (ep-source-snapshot-consistent-p cache source)
                (ep-read-cell key cache))
           (equal (ep-read-cell key cache) (ep-read-cell key source)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-source-snapshot-consistent-p cache source)
                  :in-theory (enable ep-source-snapshot-consistent-p ep-read-cell))))

(defun ep-source-missing-keys (keys cache)
  (if (endp keys)
      nil
    (if (ep-read-cell (car keys) cache)
        (ep-source-missing-keys (cdr keys) cache)
      (cons (car keys) (ep-source-missing-keys (cdr keys) cache)))))

(defthm ep-source-ready-keys-agree
  (implies (and (ep-source-snapshot-consistent-p cache source)
                (not (ep-source-missing-keys keys cache)))
           (ep-read-cells-agree-p keys cache source))
  :rule-classes nil
  :hints (("Goal" :induct (ep-source-missing-keys keys cache)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-missing-keys ep-read-cells-agree-p)))
          ("Subgoal *1/2" :use (:instance ep-source-known-cell-agrees (key (car keys))))))

;; This executable transition only sees the memoized public replies.
;; A driver requests either list's missing byte keys at its original
;; port and resumes with the returned cells. A completed step returns
;; the ordinary full reader's exact target or rejection.
(defun ep-public-full-reader-step (cache-sha cache-shake registry issuers request presentation p)
  (if (not (ep-public-device-slot-registered-p issuers request p))
      (list :done :invalid)
    (let* ((support (ep-public-full-reader-support cache-sha cache-shake issuers request presentation p))
           (sha-keys (ep-source-missing-keys (car support) cache-sha))
           (shake-keys (ep-source-missing-keys (cadr support) cache-shake)))
      (if (or sha-keys shake-keys)
          (list :need sha-keys shake-keys)
        (list :done (ep-public-full-reader cache-sha cache-shake registry issuers request presentation p))))))

(defthm ep-public-full-reader-step-done
  (let ((step (ep-public-full-reader-step cache-sha cache-shake registry issuers request presentation p)))
    (implies (and (ep-source-snapshot-consistent-p cache-sha sha)
                  (ep-source-snapshot-consistent-p cache-shake shake)
                  (equal (car step) :done))
             (equal step
                    (list :done (ep-public-full-reader sha shake registry issuers request presentation p)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-public-full-reader-on-agreeing-cells
                          (sha cache-sha) (shake cache-shake) (other-sha sha) (other-shake shake))
                       (:instance ep-source-ready-keys-agree (cache cache-sha) (source sha)
                         (keys (car (ep-public-full-reader-support cache-sha cache-shake issuers request presentation p))))
                       (:instance ep-source-ready-keys-agree (cache cache-shake) (source shake)
                         (keys (cadr (ep-public-full-reader-support cache-sha cache-shake issuers request presentation p)))))
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-public-full-reader-step ep-public-full-reader ep-read-support-agrees-p car-cons
                               (:executable-counterpart equal))))))

;; A finite-alist driver for the transition. The supply is an oracle
;; simulation and is consulted only for the two requested key lists.
(defun ep-public-full-reader-drive (fuel cache-sha cache-shake sha shake registry issuers request presentation p)
  (let ((step (ep-public-full-reader-step cache-sha cache-shake registry issuers request presentation p)))
    (cond ((equal (car step) :done) step)
          ((zp fuel) step)
          (t (ep-public-full-reader-drive
              (1- fuel)
              (append cache-sha (ep-retain-read-cells (cadr step) sha))
              (append cache-shake (ep-retain-read-cells (caddr step) shake))
              sha shake registry issuers request presentation p)))))

(defthm ep-public-full-reader-drive-done
  (let ((out (ep-public-full-reader-drive fuel cache-sha cache-shake sha shake registry issuers request presentation p)))
    (implies (and (ep-source-snapshot-consistent-p cache-sha sha)
                  (ep-source-snapshot-consistent-p cache-shake shake)
                  (equal (car out) :done))
             (equal out (list :done (ep-public-full-reader sha shake registry issuers request presentation p)))))
  :rule-classes nil
  :hints (("Goal" :induct
           (ep-public-full-reader-drive fuel cache-sha cache-shake sha shake registry issuers request presentation p)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-full-reader-drive ep-source-consistent-append ep-source-consistent-retained-cells)))
          (and stable-under-simplificationp
               '(:use ep-public-full-reader-step-done))))

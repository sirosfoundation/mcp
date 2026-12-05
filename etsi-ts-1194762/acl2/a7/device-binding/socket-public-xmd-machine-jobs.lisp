; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-xmd-machine")

(local (defthm ep-acquired-list-associative
  (equal (append (append x y) z)
         (append x (append y z)))
  :hints (("Goal" :induct (len x)
                  :in-theory (union-theories (theory 'ground-zero) '(binary-append))))))

(local (defthm ep-retain-read-cells-distributes-append
  (equal (ep-retain-read-cells (append x y) source)
         (append (ep-retain-read-cells x source) (ep-retain-read-cells y source)))
  :hints (("Goal" :induct (len x)
                  :in-theory (union-theories (theory 'ground-zero) '(ep-retain-read-cells binary-append))))))

(defthm ep-source-load-keys-compose
  (equal (ep-source-load-keys next (ep-source-load-keys first cache source) source)
         (ep-source-load-keys (append first next) cache source))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-load-keys ep-retain-read-cells-distributes-append
                                 ep-acquired-list-associative)))))

(defthm ep-source-load-empty
  (implies (ep-source-snapshot-consistent-p cache source)
           (equal (ep-source-load-keys nil cache source) cache))
  :hints (("Goal" :induct (ep-source-snapshot-consistent-p cache source)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-load-keys ep-source-snapshot-consistent-p
                                 ep-retain-read-cells binary-append)))))

(defthm ep-source-drive-xmd-loads-its-trace
  (implies (ep-source-snapshot-consistent-p cache source)
           (equal (cadr (ep-source-drive-xmd cache source msg dst))
                  (ep-source-load-keys (car (ep-source-drive-xmd cache source msg dst)) cache source)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-drive-xmd ep-source-load-keys-compose ep-source-load-empty
                                 car-cons cdr-cons binary-append)))))

;; Each job contains an ordinary (message . DST) pair. Later jobs
;; reuse the preceding actual cache through the same SHA oracle.
(defun ep-source-xmd-jobs-keys (sha jobs)
  (if (endp jobs) nil
    (append (ep-read-only-xmd-trace sha (caar jobs) (cdar jobs))
            (ep-source-xmd-jobs-keys sha (cdr jobs)))))

(defun ep-source-drive-xmd-jobs (cache sha jobs)
  (if (endp jobs) cache
    (ep-source-drive-xmd-jobs
     (cadr (ep-source-drive-xmd cache sha (caar jobs) (cdar jobs)))
     sha (cdr jobs))))

(defthm ep-source-xmd-jobs-keys-append
  (equal (ep-source-xmd-jobs-keys sha (append left right))
         (append (ep-source-xmd-jobs-keys sha left) (ep-source-xmd-jobs-keys sha right)))
  :hints (("Goal" :induct (len left)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-xmd-jobs-keys ep-acquired-list-associative binary-append)))))

(defthm ep-source-drive-xmd-jobs-loads
  (implies (ep-source-snapshot-consistent-p cache sha)
           (equal (ep-source-drive-xmd-jobs cache sha jobs)
                  (ep-source-load-keys (ep-source-xmd-jobs-keys sha jobs) cache sha)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-source-drive-xmd-jobs cache sha jobs)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-drive-xmd-jobs ep-source-xmd-jobs-keys ep-source-load-empty
                                 ep-source-drive-xmd-cache-consistent ep-source-load-keys-compose)))
          ("Subgoal *1/2" :use
           ((:instance ep-source-drive-xmd-loads-its-trace (source sha)
                        (msg (caar jobs)) (dst (cdar jobs)))
            (:instance ep-source-drive-xmd-trace (source sha)
                        (msg (caar jobs)) (dst (cdar jobs)))))))

(defthm ep-source-drive-xmd-jobs-ready
  (implies (ep-source-snapshot-consistent-p cache sha)
           (ep-read-cells-agree-p (ep-source-xmd-jobs-keys sha jobs) sha
                                 (ep-source-drive-xmd-jobs cache sha jobs)))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-source-drive-xmd-jobs-loads
            (:instance ep-source-load-keys-agrees (keys (ep-source-xmd-jobs-keys sha jobs)) (source sha)))
                  :in-theory (theory 'minimal-theory))))

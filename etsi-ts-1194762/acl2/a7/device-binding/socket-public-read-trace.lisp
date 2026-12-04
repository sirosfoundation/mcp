; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-device-read-only")

;; Both byte-table readers treat a missing or nonpair reply as absent.
(defun ep-read-cell (key table)
  (let ((entry (assoc-equal key table)))
    (if (consp entry) entry nil)))

(local
 (defthm ep-assoc-key-when-present
   (implies (consp (assoc-equal key table)) (equal (car (assoc-equal key table)) key))
   :hints (("Goal" :induct (assoc-equal key table)))))

;; Preserve the first matching entry for each actual key. An absent key
;; remains absent. Repeated reads do not create an independent table cell.
(defun ep-retain-read-cells (keys table)
  (if (endp keys)
      nil
    (let ((entry (ep-read-cell (car keys) table)))
      (if entry
          (cons entry (ep-retain-read-cells (cdr keys) table))
        (ep-retain-read-cells (cdr keys) table)))))

(defthm ep-retain-read-cells-lookup
  (equal (ep-read-cell key (ep-retain-read-cells keys table))
         (if (member-equal key keys) (ep-read-cell key table) nil))
  :hints (("Goal" :induct (ep-retain-read-cells keys table)
                  :expand ((:free (key entry tail) (ep-read-cell key (cons entry tail))))
                  :in-theory (enable ep-retain-read-cells ep-read-cell))))

(defun ep-read-cells-agree-p (keys table other)
  (if (endp keys)
      t
    (and (equal (ep-read-cell (car keys) table) (ep-read-cell (car keys) other))
         (ep-read-cells-agree-p (cdr keys) table other))))

(defthm ep-read-cells-agree-append
  (equal (ep-read-cells-agree-p (append left right) table other)
         (and (ep-read-cells-agree-p left table other)
              (ep-read-cells-agree-p right table other)))
  :hints (("Goal" :induct (ep-read-cells-agree-p left table other)
                  :in-theory (enable ep-read-cells-agree-p))))

(local
 (defthm ep-agree-with-retained-read-subset
   (implies (subsetp-equal keys keep)
            (ep-read-cells-agree-p keys table (ep-retain-read-cells keep table)))
   :hints (("Goal" :induct (len keys)
                   :in-theory (e/d (ep-read-cells-agree-p subsetp-equal) (ep-read-cell))))))

(defthm ep-agree-with-retained-read-cells
  (ep-read-cells-agree-p keys table (ep-retain-read-cells keys table))
  :hints (("Goal" :use (:instance ep-agree-with-retained-read-subset (keep keys)))))

;; Compute the actual adaptive XMD keys on the original table. The trace
;; includes the missing key at a first failed read and stops there.
(defun ep-read-only-xmd-trace (sha msg dst)
  (if (> (len dst) 255)
      nil
    (let* ((key0 (ep-xmd-b0-input msg dst))
           (b0 (ep-read-only-sha256 sha key0)))
      (cons key0
            (if (mm-failp b0)
                nil
              (let* ((key1 (ep-xmd-block-input b0 1 dst))
                     (b1 (ep-read-only-sha256 sha key1)))
                (cons key1
                      (if (mm-failp b1)
                          nil
                        (list (ep-xmd-block-input (mm-strxor b0 b1) 2 dst))))))))))

(defthm ep-read-only-xmd-trace-agrees
  (implies (ep-read-cells-agree-p (ep-read-only-xmd-trace sha msg dst) sha other)
           (equal (ep-read-only-xmd-48 sha msg dst) (ep-read-only-xmd-48 other msg dst)))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-read-only-xmd-trace ep-read-cells-agree-p ep-read-only-xmd-48
                                   ep-read-only-sha256 ep-read-cell mm-failp)
                                  (ep-xmd-b0-input ep-xmd-block-input mm-strxor assoc-equal take)))))

(defthm ep-read-only-xmd-word-retained-trace
  (equal (ep-read-only-xmd-word (ep-retain-read-cells (ep-read-only-xmd-trace sha msg dst) sha) msg dst modulus)
         (ep-read-only-xmd-word sha msg dst modulus))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-read-only-xmd-trace-agrees
                                  (other (ep-retain-read-cells (ep-read-only-xmd-trace sha msg dst) sha))))
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-read-only-xmd-word ep-agree-with-retained-read-cells)))))

;; The inner SHA reply controls the second SHA address. Its reply controls
;; the SHAKE address. Record each key only if the original read reaches it.
(defun ep-read-only-device-observation-trace (sha key)
  (let* ((msg (nth 0 key))
         (inner (ep-read-only-sha256 sha msg)))
    (if (mm-failp inner)
        (list (list msg) nil)
      (let* ((binding (ep-root-input-with-digest inner (nth 1 key) (nth 2 key) (nth 3 key) (nth 4 key) (nth 5 key)))
             (root (ep-read-only-sha256 sha binding)))
        (list (list msg binding)
              (if (mm-failp root) nil (list (ep-derivation-input :sm-bits root 0))))))))

(defthm ep-read-only-device-observation-trace-agrees
  (let ((reads (ep-read-only-device-observation-trace sha key)))
    (implies (and (ep-read-cells-agree-p (car reads) sha other-sha)
                  (ep-read-cells-agree-p (cadr reads) shake other-shake))
             (equal (ep-read-only-device-observation sha shake key)
                    (ep-read-only-device-observation other-sha other-shake key))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-read-only-device-observation-trace ep-read-cells-agree-p
                                   ep-read-only-device-observation ep-read-only-sha256 ep-read-only-shake256-16
                                   ep-read-only-raw-digest ep-derivation-address ep-derivation-input ep-read-cell mm-failp)
                                  (ep-root-input-with-digest mm-os2ip assoc-equal mod)))))

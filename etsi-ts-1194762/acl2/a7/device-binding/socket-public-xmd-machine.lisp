; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-reader-machine")

;; Public lookups extend the memo alist in first-match order. The
;; continuation sees only cached replies, with the original fail marker.
(defun ep-source-load-keys (keys cache source)
  (append cache (ep-retain-read-cells keys source)))

(local (defthm ep-source-consistent-is-alist
  (implies (ep-source-snapshot-consistent-p cache source) (alistp cache))
  :hints (("Goal" :induct (ep-source-snapshot-consistent-p cache source)
                  :in-theory (enable ep-source-snapshot-consistent-p alistp)))))

(defthm ep-read-cell-append
  (implies (alistp first)
           (equal (ep-read-cell key (append first rest))
                  (or (ep-read-cell key first) (ep-read-cell key rest))))
  :hints (("Goal" :induct (assoc-equal key first)
                  :in-theory (enable ep-read-cell alistp))))

(defthm ep-source-load-keys-consistent
  (implies (ep-source-snapshot-consistent-p cache source)
           (ep-source-snapshot-consistent-p (ep-source-load-keys keys cache source) source))
  :hints (("Goal" :in-theory (enable ep-source-load-keys))))

(defthm ep-source-loaded-cell
  (implies (and (ep-source-snapshot-consistent-p cache source)
                (or (member-equal key keys)
                    (equal (ep-read-cell key cache) (ep-read-cell key source))))
           (equal (ep-read-cell key (ep-source-load-keys keys cache source))
                  (ep-read-cell key source)))
  :rule-classes nil
  :hints (("Goal" :use (ep-source-known-cell-agrees ep-source-consistent-is-alist)
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-source-load-keys ep-read-cell-append ep-retain-read-cells-lookup))))
  )

(defthm ep-source-load-keys-keep-agreement
  (implies (and (ep-source-snapshot-consistent-p cache source)
                (ep-read-cells-agree-p used source cache))
           (ep-read-cells-agree-p used source (ep-source-load-keys keys cache source)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-read-cells-agree-p used source cache)
                  :in-theory (union-theories (theory 'ground-zero) '(ep-read-cells-agree-p)))
          ("Subgoal *1/2" :use ((:instance ep-source-loaded-cell (key (car used)))))))

(local (defthm ep-source-subset-loaded-keys-agree
  (implies (and (ep-source-snapshot-consistent-p cache source)
                (subsetp-equal used keys))
           (ep-read-cells-agree-p used source (ep-source-load-keys keys cache source)))
  :rule-classes nil
  :hints (("Goal" :induct (len used)
                  :in-theory (union-theories (theory 'ground-zero) '(subsetp-equal ep-read-cells-agree-p)))
          ("Subgoal *1/1" :use (:instance ep-source-loaded-cell (key (car used)))))))

(defthm ep-source-load-keys-agrees
  (implies (ep-source-snapshot-consistent-p cache source)
           (ep-read-cells-agree-p keys source (ep-source-load-keys keys cache source)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-source-subset-loaded-keys-agree (used keys)))))

(local (defthm ep-source-loaded-sha
  (implies (and (ep-source-snapshot-consistent-p cache source) (member-equal key keys))
           (equal (ep-read-only-sha256 (ep-source-load-keys keys cache source) key)
                  (ep-read-only-sha256 source key)))
  :hints (("Goal"
           :use ep-source-loaded-cell
           :in-theory (e/d (ep-read-cell ep-read-only-sha256)
                           (ep-source-load-keys ep-source-snapshot-consistent-p ep-retain-read-cells
                            ep-read-cell-append ep-source-consistent-append))))))

;; B0 runs before B1, which uses B0. B2 uses the XOR of those actual
;; public replies. The shared primitive determines each recorded address.
(defun ep-source-drive-xmd (cache source msg dst)
  (if (> (len dst) 255)
      (list nil cache)
    (let* ((key0 (ep-xmd-b0-input msg dst))
           (next0 (ep-source-load-keys (list key0) cache source))
           (b0 (ep-read-only-sha256 next0 key0)))
      (if (mm-failp b0)
          (list (list key0) next0)
        (let* ((key1 (ep-xmd-block-input b0 1 dst))
               (next1 (ep-source-load-keys (list key1) next0 source))
               (b1 (ep-read-only-sha256 next1 key1)))
          (if (mm-failp b1)
              (list (list key0 key1) next1)
            (let* ((key2 (ep-xmd-block-input (mm-strxor b0 b1) 2 dst))
                   (next2 (ep-source-load-keys (list key2) next1 source)))
              (list (list key0 key1 key2) next2))))))))

(defthm ep-source-drive-xmd-trace
  (implies (ep-source-snapshot-consistent-p cache source)
           (equal (car (ep-source-drive-xmd cache source msg dst))
                  (ep-read-only-xmd-trace source msg dst)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-drive-xmd ep-read-only-xmd-trace ep-source-loaded-sha
                                 ep-source-load-keys-consistent car-cons member-equal)))))

(defthm ep-source-drive-xmd-cache-consistent
  (implies (ep-source-snapshot-consistent-p cache source)
           (ep-source-snapshot-consistent-p (cadr (ep-source-drive-xmd cache source msg dst)) source))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-drive-xmd ep-source-load-keys-consistent car-cons cdr-cons)))))

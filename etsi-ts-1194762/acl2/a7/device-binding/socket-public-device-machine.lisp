; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-xmd-machine")

;; Ask for the signing input first. Each subsequent address is computed
;; on replies already fetched from the indicated public port.
(defun ep-device-fetched-sha (sha key)
  (ep-read-only-sha256 (ep-source-load-keys (list key) nil sha) key))

(local (defthm ep-device-fetched-sha-correct
  (equal (ep-device-fetched-sha sha key) (ep-read-only-sha256 sha key))
  :hints (("Goal" :use (:instance ep-source-loaded-cell (cache nil) (source sha)
                                        (keys (list key)))
                  :in-theory (e/d (ep-device-fetched-sha ep-source-snapshot-consistent-p
                                   ep-read-cell ep-read-only-sha256)
                                  (ep-source-load-keys))))))

(defun ep-drive-observation-keys (sha key)
  (let* ((message (nth 0 key))
         (inner (ep-device-fetched-sha sha message)))
    (if (mm-failp inner)
        (list (list message) nil)
      (let* ((binding (ep-root-input-with-digest inner (nth 1 key) (nth 2 key)
                                                 (nth 3 key) (nth 4 key) (nth 5 key)))
             (root (ep-device-fetched-sha sha binding)))
        (list (list message binding)
              (if (mm-failp root) nil (list (ep-derivation-input :sm-bits root 0))))))))

(defthm ep-drive-observation-keys-correct
  (equal (ep-drive-observation-keys sha key) (ep-read-only-device-observation-trace sha key))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-drive-observation-keys ep-read-only-device-observation-trace
                               ep-device-fetched-sha-correct)))))

;; Execute the observation only on cells announced by the trace.
(defun ep-drive-device-observation (sha shake key)
  (let ((reads (ep-drive-observation-keys sha key)))
    (ep-read-only-device-observation (ep-retain-read-cells (car reads) sha)
                                     (ep-retain-read-cells (cadr reads) shake) key)))

(defthm ep-drive-device-observation-correct
  (equal (ep-drive-device-observation sha shake key) (ep-read-only-device-observation sha shake key))
  :hints (("Goal" :use (:instance ep-read-only-device-observation-trace-agrees
                         (other-sha (ep-retain-read-cells
                                      (car (ep-read-only-device-observation-trace sha key)) sha))
                         (other-shake (ep-retain-read-cells
                                        (cadr (ep-read-only-device-observation-trace sha key)) shake)))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-drive-device-observation ep-drive-observation-keys-correct
                                 ep-agree-with-retained-read-cells)))))

(defun ep-drive-raw-address-keys (sha address)
  (case (car address)
    (:sha256 (list (list (cadr address)) nil))
    (:shake256-16 (list nil (list (cadr address))))
    (:xmd-sha256-48 (list (if (mm-failp (caddr address)) nil
                            (car (ep-source-drive-xmd nil sha (caddr address) (cadr address)))) nil))
    (otherwise (list nil nil))))

(defthm ep-drive-raw-address-keys-correct
  (equal (ep-drive-raw-address-keys sha address) (ep-raw-read-support sha address))
  :hints (("Goal"
           :use (:instance ep-source-drive-xmd-trace (cache nil) (source sha)
                           (msg (caddr address)) (dst (cadr address)))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-source-snapshot-consistent-p ep-drive-raw-address-keys ep-raw-read-support)))))

(defun ep-drive-role-keys (sha role root i)
  (ep-drive-raw-address-keys sha (ep-derivation-address role root i)))

(defun ep-drive-role-list-keys (sha role count i root)
  (if (zp count)
      (list nil nil)
    (ep-append-read-support (ep-drive-role-keys sha role root i)
                            (ep-drive-role-list-keys sha role (1- count) (1+ i) root))))

(defthm ep-drive-role-keys-correct
  (equal (ep-drive-role-keys sha role root i) (ep-derivation-row-support sha role root i))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-drive-role-keys ep-derivation-row-support ep-drive-raw-address-keys-correct)))))

(defthm ep-drive-role-list-keys-correct
  (equal (ep-drive-role-list-keys sha role count i root) (ep-derivation-rows-support sha role count i root))
  :hints (("Goal" :induct (ep-drive-role-list-keys sha role count i root)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-drive-role-list-keys ep-derivation-rows-support ep-drive-role-keys-correct)))))

(defun ep-drive-challenge-keys (sha root count profile)
  (ep-append-read-support (ep-drive-role-list-keys sha :transfer count 0 root)
    (ep-append-read-support (ep-drive-role-keys sha :sm-bits root 0)
      (ep-append-read-support (if (equal profile *ep-profile-separate*)
                                  (ep-drive-role-list-keys sha :pa *ep-sm-rounds* 0 root)
                                (list nil nil))
        (ep-append-read-support (ep-drive-role-keys sha :on-curve root 0)
                                (ep-drive-role-keys sha :link root 0))))))

(defthm ep-drive-challenge-keys-correct
  (equal (ep-drive-challenge-keys sha root count profile) (ep-device-challenge-support sha root count profile))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-drive-challenge-keys ep-device-challenge-support
                               ep-drive-role-keys-correct ep-drive-role-list-keys-correct)))))

(defun ep-drive-device-input-keys (sha shake msg pr decoded bits)
  (let* ((key (ep-logical-device-address msg pr))
         (reads (ep-drive-observation-keys sha key))
         (obs (ep-drive-device-observation sha shake key)))
    (if (mm-failp obs)
        reads
      (ep-append-read-support reads
        (ep-drive-challenge-keys sha (nth 2 obs) (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded))
                                 (nth 1 decoded))))))

(defthm ep-drive-device-input-keys-correct
  (equal (ep-drive-device-input-keys sha shake msg pr decoded bits)
         (ep-selected-device-input-support sha shake msg pr decoded bits))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                              '(ep-drive-device-input-keys ep-selected-device-input-support
                                ep-drive-observation-keys-correct ep-drive-device-observation-correct
                                ep-drive-challenge-keys-correct)))))

(defun ep-drive-device-keys (sha shake ec view params proof bits)
  (let ((decoded (ep-decode-params params)))
    (if (or (eq decoded :invalid) (not (equal (nth 0 decoded) 1)))
        (list nil nil)
      (let ((pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded))))
        (if (eq pr :invalid) (list nil nil)
          (ep-drive-device-input-keys sha shake (ep-device-message-from-proof ec view params pr) pr decoded bits))))))

(defthm ep-drive-device-keys-correct
  (equal (ep-drive-device-keys sha shake ec view params proof bits)
         (ep-selected-device-preparation-support sha shake ec view params proof bits))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-drive-device-keys ep-selected-device-preparation-support
                               ep-drive-device-input-keys-correct)))))

;; A missing reply, malformed proof or unused challenge is covered by the same
;; equality as a successful verification. The two tables remain separate.
(defthm ep-drive-device-keys-full-check
  (let ((keys (ep-drive-device-keys sha shake ec view params proof bits)))
    (equal (ep-read-only-device-proof-body (ep-retain-read-cells (car keys) sha)
                                            (ep-retain-read-cells (cadr keys) shake)
                                            ec view params proof bits)
           (ep-read-only-device-proof-body sha shake ec view params proof bits)))
  :rule-classes nil
  :hints (("Goal" :use ep-selected-device-proof-body-on-retained-cells
                  :in-theory (union-theories (theory 'minimal-theory) '(ep-drive-device-keys-correct)))))

(defun ep-drive-plugin-keys (sha shake request parsed statements p)
  (let* ((pe (nth p (a7-req-plugins request)))
         (pid (a7-pe-plugin-id pe))
         (params (a7-pe-params pe))
         (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
         (view (nth p (nth 1 statements)))
         (proof (nth p (nth 1 parsed)))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
    (if (and (equal pid *a7-plugin-id-device-binding*)
             (not (eq bits :invalid))
             (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits))))
        (ep-drive-device-keys sha shake ec view params proof bits)
      (list nil nil))))

(defthm ep-drive-plugin-keys-correct
  (equal (ep-drive-plugin-keys sha shake request parsed statements p)
         (ep-public-plugin-read-support sha shake request parsed statements p))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-drive-plugin-keys ep-public-plugin-read-support ep-drive-device-keys-correct)))))

(defun ep-drive-all-plugin-keys (sha shake request parsed statements n)
  (if (zp n)
      (list nil nil)
    (ep-append-read-support
     (ep-drive-all-plugin-keys sha shake request parsed statements (1- n))
     (ep-drive-plugin-keys sha shake request parsed statements (1- n)))))

(defthm ep-drive-all-plugin-keys-correct
  (equal (ep-drive-all-plugin-keys sha shake request parsed statements n)
         (ep-public-all-plugins-read-support sha shake request parsed statements n))
  :hints (("Goal" :induct (ep-drive-all-plugin-keys sha shake request parsed statements n)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-drive-all-plugin-keys ep-public-all-plugins-read-support
                                 ep-drive-plugin-keys-correct)))))

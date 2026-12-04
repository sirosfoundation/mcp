; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-read-trace")
(include-book "socket-read-only-equations")

(defun ep-append-read-support (left right)
  (list (append (car left) (car right)) (append (cadr left) (cadr right))))

(defun ep-read-support-agrees-p (support sha shake other-sha other-shake)
  (and (ep-read-cells-agree-p (car support) sha other-sha)
       (ep-read-cells-agree-p (cadr support) shake other-shake)))

(defthm ep-read-support-agrees-append
  (equal (ep-read-support-agrees-p (ep-append-read-support left right) sha shake other-sha other-shake)
         (and (ep-read-support-agrees-p left sha shake other-sha other-shake)
              (ep-read-support-agrees-p right sha shake other-sha other-shake)))
  :hints (("Goal" :in-theory (enable ep-read-support-agrees-p ep-append-read-support))))

(defun ep-raw-read-support (sha address)
  (case (car address)
    (:sha256 (list (list (cadr address)) nil))
    (:shake256-16 (list nil (list (cadr address))))
    (:xmd-sha256-48 (list (if (mm-failp (caddr address)) nil
                           (ep-read-only-xmd-trace sha (caddr address) (cadr address))) nil))
    (otherwise (list nil nil))))

(defthm ep-raw-read-support-agrees
  (implies (ep-read-support-agrees-p (ep-raw-read-support sha address) sha shake other-sha other-shake)
           (equal (ep-read-only-raw-digest sha shake address)
                  (ep-read-only-raw-digest other-sha other-shake address)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-read-only-xmd-trace-agrees
                                  (msg (caddr address)) (dst (cadr address)) (other other-sha))
                  :in-theory (e/d (ep-raw-read-support ep-read-support-agrees-p ep-read-cells-agree-p
                                   ep-read-cell ep-read-only-raw-digest ep-read-only-sha256 ep-read-only-shake256-16)
                                  (ep-read-only-xmd-trace ep-read-only-xmd-48 mm-failp assoc-equal)))))

(defun ep-derivation-row-support (sha role root i)
  (ep-raw-read-support sha (ep-derivation-address role root i)))

(defun ep-derivation-rows-support (sha role count i root)
  (if (zp count)
      (list nil nil)
    (ep-append-read-support (ep-derivation-row-support sha role root i)
                            (ep-derivation-rows-support sha role (1- count) (1+ i) root))))

(defthm ep-derivation-row-support-agrees
  (implies (ep-read-support-agrees-p (ep-derivation-row-support sha role root i) sha shake other-sha other-shake)
           (equal (ep-read-only-derivation-row sha shake role root i b-c)
                  (ep-read-only-derivation-row other-sha other-shake role root i b-c)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-raw-read-support-agrees (address (ep-derivation-address role root i)))
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-derivation-row-support ep-read-only-derivation-row)))))

(defthm ep-derivation-rows-support-agrees
  (implies (ep-read-support-agrees-p (ep-derivation-rows-support sha role count i root) sha shake other-sha other-shake)
           (equal (ep-read-only-derivation-rows sha shake role count i root b-c)
                  (ep-read-only-derivation-rows other-sha other-shake role count i root b-c)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-derivation-rows-support sha role count i root)
                  :in-theory (e/d (ep-derivation-rows-support ep-read-only-derivation-rows)
                                  (ep-read-only-derivation-row ep-derivation-row-support ep-read-support-agrees-p
                                   ep-append-read-support)))
          ("Subgoal *1/2" :use ep-derivation-row-support-agrees)))

;; The roles depend on the accepted profile. They use the actual observed
;; root. On a failure this support may include later unvisited role reads.
(defun ep-device-challenge-support (sha root count profile)
  (ep-append-read-support (ep-derivation-rows-support sha :transfer count 0 root)
    (ep-append-read-support (ep-derivation-row-support sha :sm-bits root 0)
      (ep-append-read-support (if (equal profile *ep-profile-separate*)
                                (ep-derivation-rows-support sha :pa *ep-sm-rounds* 0 root)
                              (list nil nil))
        (ep-append-read-support (ep-derivation-row-support sha :on-curve root 0)
                                (ep-derivation-row-support sha :link root 0))))))

(defthm ep-device-challenge-support-agrees
  (implies (ep-read-support-agrees-p (ep-device-challenge-support sha root count profile)
                                    sha shake other-sha other-shake)
           (equal (ep-read-only-ecdsa-pop-challenges sha shake root count b-c profile)
                  (ep-read-only-ecdsa-pop-challenges other-sha other-shake root count b-c profile)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-derivation-rows-support-agrees (role :transfer) (i 0))
                        (:instance ep-derivation-rows-support-agrees (role :pa) (count *ep-sm-rounds*) (i 0))
                        (:instance ep-raw-read-support-agrees (address (ep-derivation-address :sm-bits root 0)))
                        (:instance ep-derivation-row-support-agrees (role :on-curve) (i 0))
                        (:instance ep-derivation-row-support-agrees (role :link) (i 0)))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-device-challenge-support ep-derivation-row-support
                                 ep-read-only-ecdsa-pop-challenges ep-read-support-agrees-append
                                 mm-failp car-cons cdr-cons)))))

(local
 (defthm ep-observation-read-support-agrees
   (implies (ep-read-support-agrees-p (ep-read-only-device-observation-trace sha key)
                                     sha shake other-sha other-shake)
            (equal (ep-read-only-device-observation sha shake key)
                   (ep-read-only-device-observation other-sha other-shake key)))
   :rule-classes nil
   :hints (("Goal" :use ep-read-only-device-observation-trace-agrees
                   :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-read-support-agrees-p))))))

(defun ep-selected-device-input-support (sha shake msg pr decoded bits)
  (let* ((key (ep-logical-device-address msg pr))
         (obs (ep-read-only-device-observation sha shake key))
         (reads (ep-read-only-device-observation-trace sha key)))
    (if (mm-failp obs)
        reads
      (ep-append-read-support reads
        (ep-device-challenge-support sha (nth 2 obs) (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded))
                                     (nth 1 decoded))))))

(defthm ep-selected-device-input-support-agrees
  (implies (ep-read-support-agrees-p (ep-selected-device-input-support sha shake msg pr decoded bits)
                                    sha shake other-sha other-shake)
           (equal (ep-read-only-device-inputs sha shake msg pr decoded bits)
                  (ep-read-only-device-inputs other-sha other-shake msg pr decoded bits)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-observation-read-support-agrees
                                  (key (ep-logical-device-address msg pr)))
                        (:instance ep-device-challenge-support-agrees
                          (root (nth 2 (ep-read-only-device-observation sha shake (ep-logical-device-address msg pr))))
                          (count (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded)))
                          (profile (nth 1 decoded)) (b-c (nth 3 decoded))))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-selected-device-input-support ep-read-support-agrees-append
                                 ep-read-only-device-inputs mm-failp)))))

(defun ep-selected-device-preparation-support (sha shake ec view params proof bits)
  (let* ((decoded (ep-decode-params params))
         (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded))))
    (if (or (eq decoded :invalid) (not (equal (nth 0 decoded) 1)) (eq pr :invalid))
        (list nil nil)
      (ep-selected-device-input-support sha shake (ep-device-message-from-proof ec view params pr) pr decoded bits))))

(defthm ep-selected-device-preparation-support-agrees
  (implies (ep-read-support-agrees-p (ep-selected-device-preparation-support sha shake ec view params proof bits)
                                    sha shake other-sha other-shake)
           (equal (ep-read-only-prepare-device sha shake ec view params proof bits)
                  (ep-read-only-prepare-device other-sha other-shake ec view params proof bits)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-selected-device-input-support-agrees
                         (decoded (ep-decode-params params))
                         (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                               (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params))))
                         (msg (ep-device-message-from-proof ec view params
                               (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                                 (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params)))))))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-selected-device-preparation-support ep-read-only-prepare-device eq)))))

(defthm ep-selected-device-preparation-on-retained-cells
  (let* ((support (ep-selected-device-preparation-support sha shake ec view params proof bits))
         (sha-cells (ep-retain-read-cells (car support) sha))
         (shake-cells (ep-retain-read-cells (cadr support) shake)))
    (equal (ep-read-only-prepare-device sha-cells shake-cells ec view params proof bits)
           (ep-read-only-prepare-device sha shake ec view params proof bits)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-selected-device-preparation-support-agrees
                         (other-sha (ep-retain-read-cells (car (ep-selected-device-preparation-support
                                                               sha shake ec view params proof bits)) sha))
                         (other-shake (ep-retain-read-cells (cadr (ep-selected-device-preparation-support
                                                                   sha shake ec view params proof bits)) shake))))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-read-support-agrees-p ep-agree-with-retained-read-cells)))))

;; The retained cells preserve the actual selected source device verifier,
;; including its four comparison families and any failure result.
(defthm ep-selected-device-proof-body-on-retained-cells
  (let* ((support (ep-selected-device-preparation-support sha shake ec view params proof bits))
         (sha-cells (ep-retain-read-cells (car support) sha))
         (shake-cells (ep-retain-read-cells (cadr support) shake)))
    (equal (ep-read-only-device-proof-body sha-cells shake-cells ec view params proof bits)
           (ep-read-only-device-proof-body sha shake ec view params proof bits)))
  :rule-classes nil
  :hints (("Goal" :use ep-selected-device-preparation-on-retained-cells
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-read-only-device-proof-body)))))

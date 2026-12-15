; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "four-common-wallet")
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))

;; Same expansion as FourWallet.Bridge.wire for the registered profile.
(defun four-flat-payload (bp dp np ep)
  (append '(66 67 68 80 1 1 0 0)
          (a7-var32 bp) '(3)
          (a7-var8 (mm-ascii "date-range/1")) (a7-var32 dp)
          (a7-var8 (mm-ascii "pseudonym/1")) (a7-var32 np)
          (a7-var8 (mm-ascii "ecdsa-pop/1")) (a7-var32 ep)))

(defthm four-flat-payload-actual
  (implies (four-wallet-proof-bounds bp dp np ep)
           (and (equal (four-wallet-wire bp dp np ep) (four-flat-payload bp dp np ep))
                (equal (len (four-flat-payload bp dp np ep))
                       (+ 62 (len bp) (len dp) (len np) (len ep)))
                (<= (len (four-flat-payload bp dp np ep)) *a7-max-presentation*)))
  :rule-classes nil
  :hints (("Goal" :use four-wallet-encode-ok
           :in-theory (enable four-flat-payload four-wallet-wire four-wallet-proof-bounds
                              a7-encode-presentation a7-encode-credential-parts
                              a7-encode-plugin-parts a7-cat-list a7-fail-in
                              a7-u8 a7-u16 a7-u32 a7-uint a7-var32 mm-failp
                              (:e mm-ascii) (:e a7-var8)))))

(defthm four-flat-public-evidence
  (let* ((ip (list pk *four-schema*))
         (req (four-request pk nonce))
         (payload (four-flat-payload bp dp np ep)))
    (implies (and (four-wallet-inputs pk nonce bp dp np ep)
                  (four-pm-callbacks ip req payload *four-audience*)
                  (ep-concrete-full-verifier-reads-agree sha shake *four-ids*
                    (list ip) req payload))
             (four-record-links sha shake pk nonce payload)))
  :rule-classes nil
  :hints (("Goal" :use (four-wallet-common-evidence four-flat-payload-actual)
           :in-theory (union-theories (theory 'minimal-theory) '(four-wallet-inputs)))))

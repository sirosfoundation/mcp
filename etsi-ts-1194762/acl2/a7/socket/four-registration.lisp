; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; A registration for the four-entry presentation. The issuer key and the
; request nonce remain inputs. There is one signed DATE, one seed and four
; 128-bit P-256 limbs, all committed in the order given by the schema.
(in-package "ETSI-CD")
(include-book "four-entry")

(defconst *four-schema*
  (list (mm-ascii "pid-four-v1")
        (list (list (mm-ascii "birth_date") :scalars *dr-type-date* 1 17 0)
              (list (mm-ascii "nym_seed") :scalars *pm-type-nym-seed* 1 255 0)
              (list (mm-ascii "device_key") :scalars *ep-device-type-id* 4 128 0))))

(defconst *four-audience* (mm-ascii "verifier.example"))
(defconst *four-date-params* (dr-encode-date-params :none '(2008 1 1)))
(defconst *four-nym-params*
  (a7-cat (a7-var8 *pm-config-known-offender*) (a7-var8 *four-audience*)))
(defconst *four-ep-params*
  (a7-cat (a7-u8 1) (a7-var8 *ep-profile-shared*) (a7-u8 2) (a7-u16 112) (a7-u16 8)))
(defconst *four-ids*
  (list *dr-plugin-id* *pm-plugin-id* *a7-plugin-id-device-binding*))
(defconst *four-entries*
  (list (list *dr-plugin-id* 0 (mm-ascii "birth_date") *four-date-params*)
        (list *pm-plugin-id* 0 (mm-ascii "nym_seed") *four-nym-params*)
        (list *a7-plugin-id-device-binding* 0 (mm-ascii "device_key") *four-ep-params*)))

(defun four-request (pk nonce)
  (list *four-audience* nonce (list (list pk (a7-schema-digest *four-schema*) nil))
        *four-entries*))

;; These octets are also checked by the Lean registered instance. Neither
;; the schema digest nor a device message is hard-coded here.
(defthm four-registration-bytes
  (and (a7-valid-schema *four-schema*)
       (equal (a7-encode-schema *four-schema*)
              '(11 112 105 100 45 102 111 117 114 45 118 49 3 10 98 105 114 116 104 95 100 97 116 101 1 11 100 97 116 101 45 112 97 99 107 101 100 0 1 0 17 0 8 110 121 109 95 115 101 101 100 1 21 110 121 109 45 115 101 101 100 46 105 115 115 117 101 114 45 107 110 111 119 110 0 1 0 255 0 10 100 101 118 105 99 101 95 107 101 121 1 26 112 50 53 54 45 112 111 105 110 116 45 120 121 46 101 99 100 115 97 45 115 104 97 50 53 54 0 4 0 128 0))
       (equal (len (a7-schema-message-types *four-schema*)) 6)
       (equal *four-date-params* '(2 1 50 101 229))
       (equal *four-nym-params* '(27 107 110 111 119 110 45 111 102 102 101 110 100 101 114 45 109 97 116 99 104 105 110 103 45 115 115 99 16 118 101 114 105 102 105 101 114 46 101 120 97 109 112 108 101))
       (equal *four-ep-params* '(1 18 100 114 97 102 116 48 48 45 115 104 97 114 101 100 45 98 105 116 2 0 112 0 8))
       (equal (dr-date-range-setup (nth 0 (a7-schema-attributes *four-schema*))
                                   *four-date-params*) '(0 40176))
       (equal (dr-pack-date 2000 1 1) 37200)
       (equal (ep-ecdsa-pop-check-request (nth 2 (a7-schema-attributes *four-schema*))
                                           *four-ep-params*) 128))
  :rule-classes nil)

(defthm four-registration-indexes
  (let ((request (four-request pk nonce)))
    (and (four-layout request 0 1 2)
         (equal (a7-message-indexes request 0 *four-schema*) '((0 1 2 3 4 5) nil))
         (equal (a7-found-idx (a7-find-attribute *four-schema* (mm-ascii "birth_date"))) '(0))
         (equal (a7-found-idx (a7-find-attribute *four-schema* (mm-ascii "nym_seed"))) '(1))
         (equal (a7-found-idx (a7-find-attribute *four-schema* (mm-ascii "device_key"))) '(2 3 4 5))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable a7-schema-digest))))

(defthm four-registration-valid
  (implies (and (<= 16 (len nonce)) (<= (len nonce) 64))
           (equal (a7-validate-request (four-request pk nonce) (list (list pk *four-schema*)))
                  :valid))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable a7-schema-digest))))

;; Only the non-identity scope point is required by PseudonymSetup.
(defthm four-registration-plugins
  (implies (not (equal (mm-hash-to-curve-g1 *four-nym-params* *pm-nym-api-id*)
                       (mm-g1-identity)))
           (equal (four-check-entries *four-ids* (list (list pk *four-schema*))
                                      *four-entries* *four-audience*) :valid))
  :rule-classes nil)

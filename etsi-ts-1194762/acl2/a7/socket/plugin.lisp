; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The plugins of a presentation as the binding rules of Annex A clause A.7.1.9 describe them,
; for the socket theorem's premises (premises.lisp): constrained functions, one plugin_id at a
; time. Rule a) with an injective encoding (T2 of the WP6 draft), the nonce of rule b) in the
; challenge input (T1), and, for proofs with several challenges, the new rule a') (T3).
;
; A plugin (encapsulate A), for a plugin_id PID, an EnvContext EC (A.7.1.9), the attribute
; specification, the view, the parameters and the proof:
;   (sock-pl-input pid ec attribute view params proof)     its challenge input;
;   (sock-pl-input-ok pid ec attribute view params proof)  the input is within its encoding's
;                                                          limits;
;   (sock-pl-digest-p pid)        rule a): env enters as env_digest(env_context) (t) or as env;
;   (sock-pl-bind-digest-p pid)   T1, T2: the bound values enter through a SHA-256 digest (t);
;   (sock-pl-bind-enc pid ec attribute view params proof)
;                                 the plugin-specific encoding that digest is of (for device
;                                 binding, the device message msg of A.7.2.6);
;   (sock-pl-svals pid attribute view params)  "every value of the statement" (rule a));
;   (sock-pl-fm pid view params proof)         the first message, as the verifier recomputes
;                                              it from the proof;
;   (sock-pl-hash-kind pid), (sock-pl-h2s-dst pid)  the hash of its challenge and that hash's
;                                                   domain separation tag.
; sock-pl-bound: the values that rule a) and T1 bind other than plugin_id and the first message:
; the plugin index, the nonce, env or its digest, params and the statement values.
;
; Constraints:
;  C1 sock-pl-input-injective: equal challenge inputs (of one plugin_id, within the limits) have
;     equal first messages, and equal bound values or, for a plugin that binds them through a
;     digest, distinct encodings with equal SHA-256 (a collision);
;  C2, C3 sock-pl-dsts-own: a plugin's challenge hash differs from the BBS proof's
;     (hash_to_scalar under proof_challenge_dst, A.5.7.5), and plugins with different plugin_ids
;     hash under different tags ("The domain separation tags of a plugin shall differ from every
;     other domain separation tag of the present annex and of every other plugin", A.7.1.9).
; Witness: the date-range plugin (A.7.3.5, A.7.3.7.5), exactly: its challenge input
; range_challenge's tr with binding (env_context, name, params, lo, hi, D) as DateRangeVerify
; builds it, the proof standing for its first message (D_i, A_i, B_i); env enters through
; env_digest; no bound value through another digest. C1 is then RP-7 (a)
; (rp-7-transcript-injective); C2 holds by MM-4's distinct tags, evaluated.
;
; A multi-round plugin (encapsulate B), T3: (sock-mr-input pid ec attribute view params r
; prefix), the challenge input of round r with the transcript so far PREFIX, and
; (sock-mr-input-ok ...).
;  C4 sock-mr-input-injective: equal round inputs (of one plugin_id) have equal plugin_id,
;     plugin index, nonce, env or its digest, params, statement values, round number and
;     transcript so far (sock-mr-fields).
; Witness: the encoding that is the list of those values.

(in-package "ETSI-CD")

(include-book "../range/binding")
(include-book "../envelope/plugin")
(include-book "../../cd7/verify")

;; =============================================================================================
;; A. Plugins with one challenge
;; =============================================================================================

;; The date-range binding of DateRangeVerify (A.7.3.7.5), for the witness.
(defun sock-dr-binding (ec attribute view params)
  (let ((setup (dr-date-range-setup attribute params)))
    (list ec (a7-attr-name attribute) params (nth 0 setup) (nth 1 setup)
          (nth 0 (a7-cv-commitments view)))))

(encapsulate
  (((sock-pl-input * * * * * *) => *)
   ((sock-pl-input-ok * * * * * *) => *)
   ((sock-pl-digest-p *) => *)
   ((sock-pl-bind-digest-p *) => *)
   ((sock-pl-bind-enc * * * * * *) => *)
   ((sock-pl-svals * * * *) => *)
   ((sock-pl-fm * * * *) => *)
   ((sock-pl-hash-kind *) => *)
   ((sock-pl-h2s-dst *) => *))

  (local (defun sock-pl-input (pid ec attribute view params proof)
           (declare (ignore pid))
           (rp-challenge-input *dr-instance* (sock-dr-binding ec attribute view params)
                               (nth 0 proof) (nth 1 proof) (nth 2 proof))))
  (local (defun sock-pl-input-ok (pid ec attribute view params proof)
           (declare (ignore pid))
           (rp-binding-ok *dr-instance* (sock-dr-binding ec attribute view params)
                          (nth 0 proof) (nth 1 proof) (nth 2 proof))))
  (local (defun sock-pl-digest-p (pid)
           (declare (ignore pid))
           t))
  (local (defun sock-pl-bind-digest-p (pid)
           (declare (ignore pid))
           nil))
  (local (defun sock-pl-bind-enc (pid ec attribute view params proof)
           (declare (ignore pid ec attribute view params proof))
           nil))
  (local (defun sock-pl-svals (pid attribute view params)
           (declare (ignore pid))
           (let ((setup (dr-date-range-setup attribute params)))
             (list (a7-attr-name attribute) (nth 0 setup) (nth 1 setup)
                   (nth 0 (a7-cv-commitments view))))))
  (local (defun sock-pl-fm (pid view params proof)
           (declare (ignore pid view params))
           (list (nth 0 proof) (nth 1 proof) (nth 2 proof))))
  (local (defun sock-pl-hash-kind (pid)
           (declare (ignore pid))
           :h2s))
  (local (defun sock-pl-h2s-dst (pid)
           (if (equal pid *dr-plugin-id*)
               (rp-inst-dst-challenge-h2s *dr-instance*)
             (list :other pid))))

  ;; rule a): env, or env_digest(env_context) = SHA256(env).
  (defun sock-pl-env-binding (pid env)
    (if (sock-pl-digest-p pid) (a7-sha256 env) env))

  ;; The values that rule a) and T1 bind, other than plugin_id and the first message.
  (defun sock-pl-bound (pid ec attribute view params)
    (list (a7-ec-plugin-index ec) (a7-ec-nonce ec) (sock-pl-env-binding pid (a7-ec-env ec))
          params (sock-pl-svals pid attribute view params)))

  (local
   (defthm sock-dr-fields-equal
     (implies (equal (rp-transcript-fields (sock-dr-binding ec1 a1 v1 pr1) ds1 as1 bs1)
                     (rp-transcript-fields (sock-dr-binding ec2 a2 v2 pr2) ds2 as2 bs2))
              (and (equal (list ds1 as1 bs1) (list ds2 as2 bs2))
                   (equal (list (a7-ec-plugin-index ec1) (a7-ec-nonce ec1)
                                (a7-sha256 (a7-ec-env ec1)) pr1
                                (list (a7-attr-name a1)
                                      (nth 0 (dr-date-range-setup a1 pr1))
                                      (nth 1 (dr-date-range-setup a1 pr1))
                                      (nth 0 (a7-cv-commitments v1))))
                          (list (a7-ec-plugin-index ec2) (a7-ec-nonce ec2)
                                (a7-sha256 (a7-ec-env ec2)) pr2
                                (list (a7-attr-name a2)
                                      (nth 0 (dr-date-range-setup a2 pr2))
                                      (nth 1 (dr-date-range-setup a2 pr2))
                                      (nth 0 (a7-cv-commitments v2)))))))
     :rule-classes nil
     :hints (("Goal" :in-theory (e/d (rp-transcript-fields sock-dr-binding rp-binding-env-context
                                      rp-binding-name rp-binding-params rp-binding-lo
                                      rp-binding-hi rp-binding-d)
                                     (a7-sha256 dr-date-range-setup a7-ec-plugin-index
                                      a7-ec-nonce a7-ec-env a7-attr-name a7-cv-commitments))))))

  ;; C1.
  (defthm sock-pl-input-injective
    (implies (and (sock-pl-input-ok pid ec1 a1 v1 pr1 proof1)
                  (sock-pl-input-ok pid ec2 a2 v2 pr2 proof2)
                  (equal (sock-pl-input pid ec1 a1 v1 pr1 proof1)
                         (sock-pl-input pid ec2 a2 v2 pr2 proof2)))
             (and (equal (sock-pl-fm pid v1 pr1 proof1) (sock-pl-fm pid v2 pr2 proof2))
                  (or (equal (sock-pl-bound pid ec1 a1 v1 pr1) (sock-pl-bound pid ec2 a2 v2 pr2))
                      (and (sock-pl-bind-digest-p pid)
                           (not (equal (sock-pl-bind-enc pid ec1 a1 v1 pr1 proof1)
                                       (sock-pl-bind-enc pid ec2 a2 v2 pr2 proof2)))
                           (equal (a7-sha256 (sock-pl-bind-enc pid ec1 a1 v1 pr1 proof1))
                                  (a7-sha256 (sock-pl-bind-enc pid ec2 a2 v2 pr2 proof2)))))))
    :rule-classes nil
    :hints (("Goal" :use ((:instance rp-7-transcript-injective
                                     (inst *dr-instance*)
                                     (b1 (sock-dr-binding ec1 a1 v1 pr1))
                                     (ds1 (nth 0 proof1)) (as1 (nth 1 proof1))
                                     (bs1 (nth 2 proof1))
                                     (b2 (sock-dr-binding ec2 a2 v2 pr2))
                                     (ds2 (nth 0 proof2)) (as2 (nth 1 proof2))
                                     (bs2 (nth 2 proof2)))
                          (:instance sock-dr-fields-equal
                                     (ds1 (nth 0 proof1)) (as1 (nth 1 proof1))
                                     (bs1 (nth 2 proof1))
                                     (ds2 (nth 0 proof2)) (as2 (nth 1 proof2))
                                     (bs2 (nth 2 proof2))))
             :in-theory (e/d (sock-pl-input-ok sock-pl-input sock-pl-fm sock-pl-bound
                              sock-pl-env-binding sock-pl-digest-p sock-pl-svals)
                             (rp-7-transcript-injective rp-binding-ok rp-challenge-input
                              rp-transcript-fields sock-dr-binding a7-sha256
                              dr-date-range-setup)))))

  ;; C2, C3.
  (defthm sock-pl-dsts-own
    (and (not (equal (list (sock-pl-hash-kind pid) (sock-pl-h2s-dst pid))
                     (list :h2s (cd7-proof-dst *mm-api-id*))))
         (implies (not (equal pid1 pid2))
                  (not (equal (list (sock-pl-hash-kind pid1) (sock-pl-h2s-dst pid1))
                              (list (sock-pl-hash-kind pid2) (sock-pl-h2s-dst pid2))))))
    :rule-classes nil
    :hints (("Goal" :in-theory (enable sock-pl-hash-kind sock-pl-h2s-dst)))))

;; =============================================================================================
;; B. Plugins with several challenges (T3)
;; =============================================================================================

(encapsulate
  (((sock-mr-input * * * * * * *) => *)
   ((sock-mr-input-ok * * * * * * *) => *))

  ;; The values round r's challenge input encodes (T3).
  (defun sock-mr-fields (pid ec attribute view params r prefix)
    (list pid (a7-ec-plugin-index ec) (a7-ec-nonce ec) (sock-pl-env-binding pid (a7-ec-env ec))
          params (sock-pl-svals pid attribute view params) r prefix))

  (local (defun sock-mr-input (pid ec attribute view params r prefix)
           (sock-mr-fields pid ec attribute view params r prefix)))
  (local (defun sock-mr-input-ok (pid ec attribute view params r prefix)
           (declare (ignore pid ec attribute view params r prefix))
           t))

  ;; C4.
  (defthm sock-mr-input-injective
    (implies (and (sock-mr-input-ok pid ec1 a1 v1 pr1 r1 x1)
                  (sock-mr-input-ok pid ec2 a2 v2 pr2 r2 x2)
                  (equal (sock-mr-input pid ec1 a1 v1 pr1 r1 x1)
                         (sock-mr-input pid ec2 a2 v2 pr2 r2 x2)))
             (equal (sock-mr-fields pid ec1 a1 v1 pr1 r1 x1)
                    (sock-mr-fields pid ec2 a2 v2 pr2 r2 x2)))
    :rule-classes nil
    :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                               '(sock-mr-input))))))

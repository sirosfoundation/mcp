; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Transfer of the module library (module.lisp, module-normalize.lisp, module-dot.lisp) to
; another model of the same constraints, by functional instantiation.
;
; Usage, after function symbols P, ID, ADD, NEG, SMUL that satisfy the constraints of the
; module encapsulate (module.lisp) under their own names:
;
;   (def-module-theory PREFIX
;     :p P :id ID :add ADD :neg NEG :smul SMUL
;     :inv INV                  ; optional: the scalar inverse the normalizer cancels
;                               ;   (default zr-inv); INV must be an integer and satisfy
;                               ;   x INV(x) = 1 mod r for x != 0 mod r
;     :inv-hints H              ; optional: hints for those two facts
;     :fns ((m-dot DOT) (m-dot-acc DOT-ACC) ...)
;                               ; optional: existing functions with the bodies of the
;                               ;   library's def-m-fn functions (m-dot-acc, m-dot,
;                               ;   m-p-listp, m-points-scale) under the substitution;
;                               ;   the others are defined as PREFIX-DOT-ACC, ...
;     :constraint-thms ((KEY THM (VAR TERM) ...) ...)
;                               ; recommended: for each constraint KEY, the instance's
;                               ;   theorem THM and the substitution that makes it the bridge
;                               ;   statement below (variables p q z s a b x); the bridge is
;                               ;   then proved by that instance in the minimal theory
;     :constraint-hints ((KEY H) ...))
;                               ; optional: hints for the bridge theorems instead, KEY one of
;                               ;   :p-booleanp :p-of-id :p-of-add :p-of-neg :p-of-smul
;                               ;   :smul-mod :add-assoc :add-comm :add-id-right
;                               ;   :add-neg-right :smul-add-points :smul-add-scalars
;                               ;   :smul-smul :smul-one :prime-order
;
; It emits, in order:
;  1. bridge theorems PREFIX-BRIDGE-<KEY>: the constraints for P, ..., SMUL, as rewrite rules
;     that do not loop (P * (ifix(s) mod r) -> P * s; prime order as a rewrite of (mod s r)
;     with the free point p); proved from :constraint-thms, else with :constraint-hints, else
;     by the current theory. All but closure and (booleanp (P x)) are disabled at the end;
;  2. PREFIX-DOT-ACC, PREFIX-DOT, PREFIX-P-LISTP, PREFIX-POINTS-SCALE (those not given in
;     :fns), the library's bodies with the substitution;
;  3. every theorem recorded with def-m-lemma, renamed M-<rest> -> PREFIX-<rest>, with the
;     same rule classes and enabled status, proved by :by functional instantiation of the
;     library theorem (obligations: the bridge theorems and the function definitions);
;  4. (in-theory (disable DOT DOT-ACC)) for the instance's dot functions (non-recursive m-dot
;     would loop with PREFIX-DOT-ACC-IS-ADD);
;  5. the normalizer: the evaluator PREFIX-MEV, the metafunction PREFIX-LC-META and the meta
;     rule PREFIX-LC-META-CORRECT (trigger: equal), a functional instance of
;     mlc-meta-correct-generic; bridge theorems PREFIX-INV-INTEGERP, PREFIX-INV-CORRECT;
;  6. theories PREFIX-ALGEBRA-RULES (the image of m-algebra-rules) and
;     PREFIX-NORMALIZE-THEORY;
;  7. an entry PREFIX in the table m-instances, for defthm-m-lincomb (below).
;
; Using equations (the normalizer does not use hypotheses):
;
;   (defthm-m-lincomb NAME
;     :hyps (H ...)                     ; m-p of the atomic points, integerp of the scalars,
;                                       ;   nonzero conditions of cancelled inverses
;     :given ((U1 V1 K1) ...)           ; known equations Ui = Vi, with multipliers Ki
;     :concl (X Y)                      ; the conclusion X = Y
;     [:instance PREFIX]                ; default m (the library's own module)
;     [:rule-classes RC] [:identity-hints H])
;
; proves (implies (and H ... (equal U1 V1) ...) (equal X Y)) when
; X - Y = (U1 - V1) * K1 + ... is an identity of the normalizer. Every non-variable atom of
; X, Y, Ui, Vi, Ki (as the normalizer parses them) is replaced by a fresh variable
; MLC-ATOM-n, with hypotheses (P MLC-ATOM-n) or (integerp MLC-ATOM-n); over those variables
; it proves the identity (local NAME-IDENTITY: no equation in the context, where ACL2 would
; rewrite Vi to Ui inside it, and nothing that could open an atom), then the conclusion
; (local NAME-GENERAL, minimal theory); NAME is the instance of NAME-GENERAL, so the user's
; context has to prove only H and that the atoms are points and integers. Division by a
; scalar d != 0 mod r is m-solve-smul (P * d = Q ==> P = Q * zr-inv(d)).

(in-package "ETSI-CD")

(include-book "module-dot")

;; ---------------------------------------------------------------------------------------------
;; Names and substitutions

(defun m-transfer-name (prefix sym)
  (let ((s (symbol-name sym)))
    (intern-in-package-of-symbol
     (concatenate 'string (symbol-name prefix) "-"
                  (if (and (< 2 (length s))
                           (equal (subseq s 0 2) "M-"))
                      (subseq s 2 (length s))
                    s))
     prefix)))

(defun m-transfer-suffix-name (prefix suffix)
  (intern-in-package-of-symbol (concatenate 'string (symbol-name prefix) suffix) prefix))

;; The members of SYMS that occur in the tree X.
(defun m-tree-symbols-in (x syms)
  (cond ((atom x) (if (member-equal x syms) (list x) nil))
        (t (union-equal (m-tree-symbols-in (car x) syms)
                        (m-tree-symbols-in (cdr x) syms)))))

;; The def-m-fn functions called by the bodies of FNS (FN-TABLE: name -> (formals body)).
(defun m-fns-in-bodies (fns fn-table)
  (if (endp fns)
      nil
    (union-equal (m-tree-symbols-in (cadr (cdr (assoc-equal (car fns) fn-table)))
                                    (strip-cars fn-table))
                 (m-fns-in-bodies (cdr fns) fn-table))))

(defun m-fn-closure (acc fn-table n)
  (if (zp n)
      acc
    (m-fn-closure (union-equal acc (m-fns-in-bodies acc fn-table)) fn-table (- n 1))))

;; The def-m-fn functions a formula depends on.
(defun m-relevant-fns (formula fn-table)
  (m-fn-closure (m-tree-symbols-in formula (strip-cars fn-table))
                fn-table
                (+ 1 (len fn-table))))

;; name -> instance name, for the def-m-fn functions.
(defun m-fn-map (prefix fn-names user-fns)
  (if (endp fn-names)
      nil
    (cons (cons (car fn-names)
                (let ((u (assoc-equal (car fn-names) user-fns)))
                  (if u (cadr u) (m-transfer-name prefix (car fn-names)))))
          (m-fn-map prefix (cdr fn-names) user-fns))))

;; Functional-substitution pairs (OLD NEW) for the names FNS.
(defun m-fi-pairs (fns map)
  (if (endp fns)
      nil
    (cons (list (car fns) (cdr (assoc-equal (car fns) map)))
          (m-fi-pairs (cdr fns) map))))

(defun m-strip-cdrs-of (keys map)
  (if (endp keys)
      nil
    (cons (cdr (assoc-equal (car keys) map))
          (m-strip-cdrs-of (cdr keys) map))))

;; ---------------------------------------------------------------------------------------------
;; The bridge theorems

;; Commutativity comes first: rules are tried newest first, so associativity is tried
;; before it.
(defun m-bridge-specs (p id add neg smul)
  `((:add-comm (implies (and (,p p) (,p q)) (equal (,add p q) (,add q p))) :rewrite)
    (:p-booleanp (booleanp (,p x)) :type-prescription)
    (:p-of-id (,p (,id)) :rewrite)
    (:p-of-add (,p (,add p q)) :rewrite)
    (:p-of-neg (,p (,neg p)) :rewrite)
    (:p-of-smul (,p (,smul p s)) :rewrite)
    (:smul-mod (equal (,smul p (mod (ifix s) *m-r*)) (,smul p s)) :rewrite)
    (:add-assoc (implies (and (,p p) (,p q) (,p z))
                         (equal (,add (,add p q) z) (,add p (,add q z))))
                :rewrite)
    (:add-id-right (implies (,p p) (equal (,add p (,id)) p)) :rewrite)
    (:add-neg-right (implies (,p p) (equal (,add p (,neg p)) (,id))) :rewrite)
    (:smul-add-points (implies (and (,p p) (,p q) (integerp s))
                               (equal (,smul (,add p q) s) (,add (,smul p s) (,smul q s))))
                      :rewrite)
    (:smul-add-scalars (implies (and (,p p) (integerp a) (integerp b))
                                (equal (,smul p (+ a b)) (,add (,smul p a) (,smul p b))))
                       :rewrite)
    (:smul-smul (implies (and (,p p) (integerp a) (integerp b))
                         (equal (,smul (,smul p a) b) (,smul p (* a b))))
                :rewrite)
    (:smul-one (implies (,p p) (equal (,smul p 1) p)) :rewrite)
    (:prime-order (implies (and (,p p) (not (equal p (,id))) (integerp s)
                                (equal (,smul p s) (,id)))
                           (equal (mod s *m-r*) 0))
                  :rewrite)))

(defun m-bridge-name (prefix key)
  (m-transfer-suffix-name prefix (concatenate 'string "-BRIDGE-" (symbol-name key))))

(defun m-bridge-names (prefix keys)
  (if (endp keys)
      nil
    (cons (m-bridge-name prefix (car keys))
          (m-bridge-names prefix (cdr keys)))))

(defun m-transfer-names (prefix syms)
  (if (endp syms)
      nil
    (cons (m-transfer-name prefix (car syms))
          (m-transfer-names prefix (cdr syms)))))

;; The bridges that stay enabled (closure and the type of P); the others are disabled.
(defconst *m-bridge-kept* '(:p-booleanp :p-of-id :p-of-add :p-of-neg :p-of-smul))

(defconst *m-bridge-algebra*
  '(:smul-mod :add-assoc :add-comm :add-id-right :add-neg-right :smul-add-points
              :smul-add-scalars :smul-smul :smul-one))

(defun m-bridge-events (prefix specs constraint-thms constraint-hints)
  (if (endp specs)
      nil
    (let* ((key (car (car specs)))
           (name (m-bridge-name prefix key))
           (thm (assoc-equal key constraint-thms))
           (hints (if thm
                      `(("Goal" :use (:instance ,(cadr thm) ,@(cddr thm))
                         :in-theory (theory 'minimal-theory)))
                    (cadr (assoc-equal key constraint-hints)))))
      (cons `(defthm ,name ,(cadr (car specs))
               :rule-classes ,(caddr (car specs))
               ,@(and hints `(:hints ,hints)))
            (m-bridge-events prefix (cdr specs) constraint-thms constraint-hints)))))

;; ---------------------------------------------------------------------------------------------
;; The instance functions and theorems

(defun m-fn-events (fn-table map user-fns)
  (if (endp fn-table)
      nil
    (let ((name (car (car fn-table)))
          (formals (car (cdr (car fn-table))))
          (body (cadr (cdr (car fn-table)))))
      (if (assoc-equal name user-fns)
          (m-fn-events (cdr fn-table) map user-fns)
        (cons `(defun ,(cdr (assoc-equal name map)) ,formals ,(sublis map body))
              (m-fn-events (cdr fn-table) map user-fns))))))

(defun m-lemma-events (prefix lemmas fn-table map prim-pairs bridges)
  (if (endp lemmas)
      nil
    (let* ((name (car (car lemmas)))
           (formula (car (cdr (car lemmas))))
           (rule-classes (cadr (cdr (car lemmas))))
           (disabled (caddr (cdr (car lemmas))))
           (new-name (m-transfer-name prefix name))
           (fns (m-relevant-fns formula fn-table))
           (fn-defs (m-strip-cdrs-of fns map)))
      (append
       (list `(defthm ,new-name ,(sublis map formula)
                :rule-classes ,(sublis map rule-classes)
                :hints (("Goal" :by (:functional-instance ,name
                                                          ,@prim-pairs
                                                          ,@(m-fi-pairs fns map))
                         :in-theory (union-theories (theory 'minimal-theory)
                                                    '(booleanp booleanp-compound-recognizer
                                                               ,@bridges ,@fn-defs))))))
       (and disabled (list `(in-theory (disable ,new-name))))
       (m-lemma-events prefix (cdr lemmas) fn-table map prim-pairs bridges)))))

;; ---------------------------------------------------------------------------------------------
;; The macro

;; The events of (def-module-theory PREFIX ...); LEMMAS and FN-TABLE are the tables
;; m-transfer-lemmas and m-transfer-functions, oldest entry first.
(defun def-module-theory-events (prefix p id add neg smul inv inv-hints user-fns
                                        constraint-thms constraint-hints lemmas fn-table)
  (let* ((specs (m-bridge-specs p id add neg smul))
         (bridges (m-bridge-names prefix (strip-cars specs)))
         (prim-map (list (cons 'm-p p) (cons 'm-id id) (cons 'm-add add) (cons 'm-neg neg)
                         (cons 'm-smul smul)))
         (prim-pairs (list (list 'm-p p) (list 'm-id id) (list 'm-add add) (list 'm-neg neg)
                           (list 'm-smul smul)))
         (map (append prim-map (m-fn-map prefix (strip-cars fn-table) user-fns)))
         (dot (cdr (assoc-equal 'm-dot map)))
         (dot-acc (cdr (assoc-equal 'm-dot-acc map)))
         (mev (m-transfer-suffix-name prefix "-MEV"))
         (mev-list (m-transfer-suffix-name prefix "-MEV-LIST"))
         (meta (m-transfer-suffix-name prefix "-LC-META"))
         (meta-thm (m-transfer-suffix-name prefix "-LC-META-CORRECT"))
         (inv-int (m-transfer-suffix-name prefix "-INV-INTEGERP"))
         (inv-correct (m-transfer-suffix-name prefix "-INV-CORRECT"))
         (algebra (m-transfer-suffix-name prefix "-ALGEBRA-RULES"))
         (syms (list p id add neg smul inv)))
    `(progn
       ,@(m-bridge-events prefix specs constraint-thms constraint-hints)
       ,@(m-fn-events fn-table map user-fns)
       ,@(m-lemma-events prefix lemmas fn-table map prim-pairs bridges)
       (in-theory (disable ,dot ,dot-acc))
       (defevaluator ,mev ,mev-list
         ((,p x) (,id) (,add x y) (,neg x) (,smul x y) (,inv x)
          (binary-+ x y) (binary-* x y) (unary-- x) (mod x y) (ifix x) (integerp x)
          (if x y z) (equal x y) (not x)))
       (defun ,meta (x)
         (mlc-meta x ',syms))
       (defthm ,inv-int
         (integerp (,inv x))
         :rule-classes :type-prescription
         ,@(and inv-hints `(:hints ,inv-hints)))
       (defthm ,inv-correct
         (implies (and (integerp x)
                       (not (equal (mod x *m-r*) 0)))
                  (equal (mod (* x (,inv x)) *m-r*) 1))
         ,@(and inv-hints `(:hints ,inv-hints)))
       (defthm ,meta-thm
         (equal (,mev x a)
                (,mev (,meta x) a))
         :hints (("Goal" :use ((:functional-instance mlc-meta-correct-generic
                                                     (mlc-ev ,mev)
                                                     (mlc-inv ,inv)
                                                     (mlc-syms (lambda () ',syms))
                                                     ,@prim-pairs))
                  :in-theory (enable ,@bridges ,inv-int ,inv-correct)))
         :rule-classes ((:meta :trigger-fns (equal))))
       (in-theory (disable ,@(set-difference-equal
                              bridges (m-bridge-names prefix *m-bridge-kept*))))
       (deftheory ,algebra
         '(,@(m-bridge-names prefix *m-bridge-algebra*)
           ,@(m-transfer-names prefix *m-algebra-derived-rules*)))
       (deftheory ,(m-transfer-suffix-name prefix "-NORMALIZE-THEORY")
         '(,meta-thm ,@(m-bridge-names prefix *m-bridge-kept*)
                     (:type-prescription ,inv-int)))
       (table m-instances ',prefix
              '((:fns ,@syms)
                (:iff . ,(m-transfer-name prefix 'm-equal-iff-difference))
                (:algebra . ,algebra)
                (:enable ,(m-bridge-name prefix :add-neg-right)
                         ,(m-transfer-name prefix 'm-smul-of-m-id)
                         ,(m-bridge-name prefix :add-id-right)
                         ,(m-transfer-name prefix 'm-add-id-left)
                         ,@(m-bridge-names prefix *m-bridge-kept*)))))))

(defmacro def-module-theory (prefix &key p id add neg smul (inv 'zr-inv) inv-hints fns
                                    constraint-thms constraint-hints)
  `(make-event
    (def-module-theory-events ',prefix ',p ',id ',add ',neg ',smul ',inv ',inv-hints ',fns
      ',constraint-thms ',constraint-hints
      (reverse (table-alist 'm-transfer-lemmas (w state)))
      (reverse (table-alist 'm-transfer-functions (w state))))))

;; The library's own module, for defthm-m-lincomb.
(table m-instances 'm
       '((:fns m-p m-id m-add m-neg m-smul zr-inv)
         (:iff . m-equal-iff-difference)
         (:algebra . m-algebra-rules)
         (:enable m-add-neg-right m-smul-of-m-id m-add-id-right m-add-id-left
                  m-p-booleanp m-p-of-m-id m-p-of-m-add m-p-of-m-neg m-p-of-m-smul)))

;; ---------------------------------------------------------------------------------------------
;; defthm-m-lincomb

;; (U1 - V1) * K1 + ... + (Un - Vn) * Kn.
(defun m-lincomb-rhs (given add neg smul)
  (let ((term `(,smul (,add ,(car (car given)) (,neg ,(cadr (car given))))
                      ,(caddr (car given)))))
    (if (endp (cdr given))
        term
      `(,add ,term ,(m-lincomb-rhs (cdr given) add neg smul)))))

(defun m-lincomb-eqs (given)
  (if (endp given)
      nil
    (cons `(equal ,(car (car given)) ,(cadr (car given)))
          (m-lincomb-eqs (cdr given)))))

(defun m-lincomb-iff-uses (given iff)
  (if (endp given)
      nil
    (cons `(:instance ,iff (x ,(car (car given))) (y ,(cadr (car given))))
          (m-lincomb-iff-uses (cdr given) iff))))

;; The atoms of the identity, found by the normalizer's parser: the atomic points of the
;; point terms PTS, the atomic scalars of their multipliers and of the scalar terms STS.
(defun m-lincomb-point-atoms (pts syms)
  (if (endp pts)
      nil
    (union-equal (strip-cars (mlc-lc (car pts) syms))
                 (m-lincomb-point-atoms (cdr pts) syms))))

(defun m-lincomb-pt-satoms (pts syms)
  (if (endp pts)
      nil
    (union-equal (mlc-lc-satoms (car pts) syms)
                 (m-lincomb-pt-satoms (cdr pts) syms))))

(defun m-lincomb-st-satoms (sts)
  (if (endp sts)
      nil
    (union-equal (mlc-satoms (car sts))
                 (m-lincomb-st-satoms (cdr sts)))))

(defun m-lincomb-scalar-atoms (pts sts syms)
  (union-equal (m-lincomb-pt-satoms pts syms)
               (m-lincomb-st-satoms sts)))

;; The atoms to generalize: calls other than quotes and INV-calls (an INV-call keeps its
;; form, with its argument generalized, so that the normalizer still cancels it).
(defun m-lincomb-keys (atoms inv)
  (cond ((endp atoms) nil)
        ((and (consp (car atoms))
              (not (eq (car (car atoms)) 'quote))
              (not (eq (car (car atoms)) inv)))
         (cons (car atoms) (m-lincomb-keys (cdr atoms) inv)))
        (t (m-lincomb-keys (cdr atoms) inv))))

;; key -> fresh variable MLC-ATOM-n.
(defun m-lincomb-var-alist (keys n pkg-witness)
  (if (endp keys)
      nil
    (cons (cons (car keys)
                (intern-in-package-of-symbol
                 (concatenate 'string "MLC-ATOM-" (coerce (explode-nonnegative-integer
                                                            n 10 nil)
                                                           'string))
                 pkg-witness))
          (m-lincomb-var-alist (cdr keys) (+ 1 n) pkg-witness))))

(mutual-recursion
 (defun m-term-replace (x alist)
   (declare (xargs :measure (acl2-count x)))
   (let ((pair (assoc-equal x alist)))
     (cond (pair (cdr pair))
           ((or (atom x) (eq (car x) 'quote)) x)
           (t (cons (car x) (m-term-replace-list (cdr x) alist))))))
 (defun m-term-replace-list (xs alist)
   (declare (xargs :measure (acl2-count xs)))
   (if (atom xs)
       nil
     (cons (m-term-replace (car xs) alist)
           (m-term-replace-list (cdr xs) alist)))))

(defun m-lincomb-types (pairs pred)
  (if (endp pairs)
      nil
    (cons (list pred (cdr (car pairs)))
          (m-lincomb-types (cdr pairs) pred))))

(defun m-lincomb-bindings (pairs)
  (if (endp pairs)
      nil
    (cons (list (cdr (car pairs)) (car (car pairs)))
          (m-lincomb-bindings (cdr pairs)))))

(defun m-term-replace-given (given alist)
  (if (endp given)
      nil
    (cons (m-term-replace-list (car given) alist)
          (m-term-replace-given (cdr given) alist))))

(defun m-lincomb-point-terms (given)
  (if (endp given)
      nil
    (list* (car (car given)) (cadr (car given)) (m-lincomb-point-terms (cdr given)))))

(defun defthm-m-lincomb-events (name hyps given concl rule-classes identity-hints inst)
  (let* ((fns (cdr (assoc-equal :fns inst)))
         (p (nth 0 fns))
         (add (nth 2 fns))
         (neg (nth 3 fns))
         (smul (nth 4 fns))
         (inv (nth 5 fns))
         (iff (cdr (assoc-equal :iff inst)))
         (enable (cdr (assoc-equal :enable inst)))
         (x (car concl))
         (y (cadr concl))
         (pts (list* x y (m-lincomb-point-terms given)))
         (sts (strip-cars (strip-cdrs (strip-cdrs given))))
         (point-keys (m-lincomb-keys (m-lincomb-point-atoms pts fns) inv))
         (scalar-keys (set-difference-equal
                       (m-lincomb-keys (m-lincomb-scalar-atoms pts sts fns) inv)
                       point-keys))
         (alist (m-lincomb-var-alist (append point-keys scalar-keys) 1 name))
         (point-alist (take (len point-keys) alist))
         (scalar-alist (nthcdr (len point-keys) alist))
         (id-name (m-transfer-suffix-name name "-IDENTITY"))
         (gen-name (m-transfer-suffix-name name "-GENERAL"))
         (hyps* (append (m-term-replace-list hyps alist)
                        (m-lincomb-types point-alist p)
                        (m-lincomb-types scalar-alist 'integerp)))
         (given* (m-term-replace-given given alist))
         (x* (m-term-replace x alist))
         (y* (m-term-replace y alist)))
    `(encapsulate
       ()
       ;; The identity, over variables for the atoms: a goal for the normalizer alone.
       (local
        (defthm ,id-name
          (implies (and ,@hyps*)
                   (equal (,add ,x* (,neg ,y*))
                          ,(m-lincomb-rhs given* add neg smul)))
          :rule-classes nil
          ,@(and identity-hints `(:hints ,identity-hints))))
       ;; The conclusion from the equations, over the same variables.
       (local
        (defthm ,gen-name
          (implies (and ,@hyps* ,@(m-lincomb-eqs given*))
                   (equal ,x* ,y*))
          :rule-classes nil
          :hints (("Goal" :use (,id-name
                                (:instance ,iff (x ,x*) (y ,y*))
                                ,@(m-lincomb-iff-uses given* iff))
                   :in-theory (union-theories (theory 'minimal-theory)
                                              '(booleanp booleanp-compound-recognizer
                                                         ,@enable))))))
       (defthm ,name
         (implies (and ,@hyps ,@(m-lincomb-eqs given))
                  (equal ,x ,y))
         :rule-classes ,rule-classes
         :hints (("Goal" :use ((:instance ,gen-name ,@(m-lincomb-bindings alist)))))))))

;; The elements of a translated (list ...) term.
(defun m-decode-list (term)
  (cond ((and (consp term) (eq (car term) 'cons) (consp (cdr term)) (consp (cddr term)))
         (cons (cadr term) (m-decode-list (caddr term))))
        ((and (consp term) (eq (car term) 'quote) (consp (cdr term)) (consp (cadr term)))
         (cons (list 'quote (car (cadr term)))
               (m-decode-list (list 'quote (cdr (cadr term))))))
        (t nil)))

(defun m-decode-given (terms)
  (if (endp terms)
      nil
    (cons (m-decode-list (car terms))
          (m-decode-given (cdr terms)))))

;; TR: the translation of (list (list HYP ...) (list X Y) (list U1 V1 K1) ...).
(defun defthm-m-lincomb-from-translation (name tr rule-classes identity-hints inst)
  (let ((parts (m-decode-list tr)))
    (defthm-m-lincomb-events name
      (m-decode-list (car parts))
      (m-decode-given (cddr parts))
      (m-decode-list (cadr parts))
      rule-classes identity-hints inst)))

(defun m-lincomb-given-lists (given)
  (if (endp given)
      nil
    (cons (cons 'list (car given))
          (m-lincomb-given-lists (cdr given)))))

(defmacro defthm-m-lincomb (name &key hyps given concl (instance 'm) rule-classes
                                 identity-hints)
  `(make-event
    (er-let* ((tr (acl2::translate '(list (list ,@hyps) (list ,@concl)
                                    ,@(m-lincomb-given-lists given))
                             t t t 'defthm-m-lincomb (w state) state)))
      (value (defthm-m-lincomb-from-translation
               ',name tr ',rule-classes ',identity-hints
               (cdr (assoc-equal ',instance (table-alist 'm-instances (w state)))))))))


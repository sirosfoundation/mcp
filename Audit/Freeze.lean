import CredProofs.Statements
import Lean

/-! Emit the elaborated first-party closure of the statement root. Every
constructor is tagged. No pretty-printing, unfolding or proof erasure. -/
namespace StatementInventory
open Lean

def tree (tag : String) (xs : List Json := []) : Json :=
  .arr ((Json.str tag :: xs).toArray)

def name : Name → Json
  | .anonymous => tree "anonymous"
  | .str p s => tree "str" [name p, toJson s]
  | .num p n => tree "num" [name p, toJson n]

def names (ns : List Name) : Json := .arr (ns.toArray.map name)

def lvl : Level → Json
  | .zero => tree "zero"
  | .succ u => tree "succ" [lvl u]
  | .max u v => tree "max" [lvl u,lvl v]
  | .imax u v => tree "imax" [lvl u,lvl v]
  | .param n => tree "param" [name n]
  | .mvar v => tree "lmvar" [name v.name]

def datum : DataValue → Json
  | .ofString s => tree "s" [toJson s]
  | .ofName n => tree "n" [name n]
  | .ofBool b => tree "b" [toJson b]
  | .ofInt i => tree "i" [toJson i]
  | .ofNat n => tree "a" [toJson n]
  | .ofSyntax _ => tree "UNSUPPORTED_SYNTAX"

def term : Expr → Json
  | .bvar i => tree "bvar" [toJson i]
  | .fvar v => tree "fvar" [name v.name]
  | .mvar v => tree "mvar" [name v.name]
  | .sort u => tree "sort" [lvl u]
  | .const n us => tree "const" (name n :: us.map lvl)
  | .app f a => tree "app" [term f, term a]
  | .lam n t b bi => tree "lam" [name n,term t,term b,toJson (reprStr bi)]
  | .forallE n t b bi => tree "forall" [name n,term t,term b,toJson (reprStr bi)]
  | .letE n t v b d => tree "let" [name n,term t,term v,term b,toJson d]
  | .lit (.natVal n) => tree "nat" [toJson n]
  | .lit (.strVal s) => tree "str" [toJson s]
  | .mdata d e => tree "mdata" [tree "kv" (d.entries.map fun (k,v) =>
      tree "pair" [name k,datum v]),term e]
  | .proj n i e => tree "proj" [name n,toJson i,term e]

def hints : ReducibilityHints → Json
  | .opaque => tree "opaque"
  | .abbrev => tree "abbrev"
  | .regular h => tree "regular" [toJson h.toNat]

def body : ConstantInfo → Json
  | .defnInfo d => tree "def" [hints d.hints,names d.all,term d.value]
  | .thmInfo d => tree "theorem" [names d.all,term d.value]
  | .opaqueInfo d => tree "opaque" [names d.all,term d.value]
  | .inductInfo d => tree "inductive" [toJson d.numParams,toJson d.numIndices,names d.all,
      names d.ctors,toJson d.numNested,toJson d.isRec,toJson d.isReflexive]
  | .ctorInfo d => tree "ctor" [name d.induct,toJson d.cidx,toJson d.numParams,toJson d.numFields]
  | .recInfo d => tree "rec" [names d.all,toJson d.numParams,toJson d.numIndices,
      toJson d.numMotives,toJson d.numMinors,toJson d.k,tree "rules" (d.rules.map fun r =>
        tree "rule" [name r.ctor,toJson r.nfields,term r.rhs])]
  | .axiomInfo _ | .quotInfo _ => tree "FORBIDDEN"

run_meta do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.toString.startsWith "CredProofs." then
      IO.println s!"MODULE\t{m}"
      for n in env.header.moduleData[i]!.constNames do
        let some d := env.find? n | throwError "absent {n}"
        if d.isUnsafe || d.isAxiom then throwError "forbidden {n}"
        let ty := (tree "decl" [name n,names d.levelParams,term d.type]).compress
        let val := (body d).compress
        if val.contains "FORBIDDEN" || val.contains "UNSUPPORTED_SYNTAX" ||
           ty.contains "UNSUPPORTED_SYNTAX" then throwError "unsupported encoding {n}"
        IO.println s!"DECL\t{m}\t{n}\t{ty}\t{val}"

end StatementInventory

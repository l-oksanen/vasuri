import VersoManual

/-!
# Docstrings with math

`{mathDocstring N}` is Verso's `{docstring N}`, but its Markdown, and that of the fields and the
constructors, is parsed with `$…$` as math, as doc-gen4 reads it; Verso parses docstrings as plain
CommonMark, which shows `$A x = b$` as written. A copy of Verso's command (v4.36.0), to be
dropped once Verso parses docstrings with `MD_FLAG_LATEXMATHSPANS`.
-/

open Lean Elab Term Verso Doc Elab ArgParse
open Verso.Genre Manual

namespace Vasuri

def mathSpans : UInt32 := MD4Lean.MD_DIALECT_COMMONMARK ||| MD4Lean.MD_FLAG_LATEXMATHSPANS

def parseDoc (docs : String) : DocElabM MD4Lean.Document := do
  let some ast := MD4Lean.parse docs mathSpans
    | throwError "Failed to parse docstring as Markdown"
  pure ast

def mathDocExtras (name : Name) (declType : Block.Docstring.DeclType) : DocElabM (Array Term) :=
  match declType with
  | .structure isClass constructor? _ fieldInfo parents _ => do
    let ctorRow : Option Term ← constructor?.mapM fun constructor => do
      let header := if isClass then "Instance Constructor" else "Constructor"
      let sigDesc : Array Term ←
        if let some docs := constructor.docstring? then
          (← parseDoc docs).blocks.mapM (blockFromMarkdownWithLean [name, constructor.name])
        else pure (#[] : Array Term)
      let sig ← `(Verso.Doc.Block.other (Verso.Genre.Manual.Block.internalSignature $(quote constructor.hlName) none) #[$sigDesc,*])
      ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.docstringSection $(quote header)) #[$sig])
    let parentsRow : Option Term ← do
      if parents.isEmpty then pure none
      else
        let inh ← ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.inheritance $(quote name) $(quote parents)) #[])
        some <$> ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.docstringSection "Extends") #[$inh])
    let fieldsRow : Option Term ← do
      let header := if isClass then "Methods" else "Fields"
      let fieldInfo := fieldInfo.filter (·.subobject?.isNone)
      let fieldSigs : Array Term ← fieldInfo.mapM fun i => do
        let inheritedFrom : Option Nat :=
          i.fieldFrom.head?.bind (fun n => parents.findIdx? (·.name == n.name))
        let sigDesc : Array Term ←
          if let some docs := i.docString? then
            (← parseDoc docs).blocks.mapM
              (blockFromMarkdownWithLean <| name :: (constructor?.map ([·.name])).getD [])
          else pure (#[] : Array Term)
        ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.fieldSignature $(quote i.visibility) $(quote i.fieldName) $(quote i.type) $(quote inheritedFrom) $(quote <| parents.map (·.parent))) #[$sigDesc,*])
      if fieldSigs.isEmpty then pure none
      else some <$> ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.docstringSection $(quote header)) #[$fieldSigs,*])
    pure <| ctorRow.toArray ++ parentsRow.toArray ++ fieldsRow.toArray
  | .inductive ctors .. => do
    let ctorSigs : Array Term ←
      ctors.mapM fun c => withTheReader Core.Context ({· with currNamespace := name}) do
        let sigDesc ←
          if let some docs := c.docstring? then
            (← parseDoc docs).blocks.mapM (blockFromMarkdownWithLean [name, c.name])
          else pure (#[] : Array Term)
        ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.constructorSignature $(quote c.signature)) #[$sigDesc,*])
    pure #[← ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.docstringSection "Constructors") #[$ctorSigs,*])]
  | _ => pure #[]

@[block_command]
def mathDocstring : BlockCommandOf DocstringConfig
  | ⟨(_, name), allowMissing, hideFields, hideCtor, customLabel⟩ => do
    withOptions (verso.docstring.allowMissing.set · allowMissing) do
      let blockStx ←
        match ← getDocString? (← getEnv) name with
        | none => pure #[]
        | some docs => (← parseDoc docs).blocks.mapM (blockFromMarkdownWithLean [name])
      let declType ← Block.Docstring.DeclType.ofName name (hideFields := hideFields)
        (hideStructureConstructor := hideCtor)
      let signature ← Signature.forName name
      let extras ← mathDocExtras name declType
      let altNames ← getStoredSuggestions name
      ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.docstring $(quote name) $(quote declType) $(quote signature) $(quote customLabel) $(quote altNames.toArray)) #[$(blockStx ++ extras),*])

end Vasuri

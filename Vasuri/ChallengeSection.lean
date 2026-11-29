import VersoManual
import Vasuri.Citation
import Vasuri.Remark
import Vasuri.Unit

/-!
# A challenge section, whole

`{challengeSection M S}` shows section `S` of challenge module `M` (also opened as
`noncomputable section S`) as it stands in the source: its
Verso module docs as prose and every other command (`variable`, declarations, examples) as
highlighted code, in source order. `{challengeSection M}` shows a module without sections whole.
Theorems are cut before `:= sorry`. Not shown: `section`, `end`, `open`, `set_option` and
declaration docstrings, which are not attested.

The module is read through Verso's literate export (`lake query +M:literate`), run in the
document's own workspace, which requires the challenge's package. A link `[locator](cite:key)` in
a module doc becomes a citation (`Vasuri.Citation`) of the reference `key`, resolved where the
command is used.
-/

open Lean Elab Term Verso Doc Elab ArgParse
open Verso.Genre Manual
open SubVerso.Highlighting
open VersoLiterate
open Verso.Genre.Manual.InlineLean.Scopes (runWithOpenDecls)

namespace Vasuri

structure ChallengeSectionConfig where
  module : Name
  «section» : Option Name

instance {m : Type → Type} [Monad m] [MonadError m] : FromArgs ChallengeSectionConfig m where
  fromArgs :=
    ChallengeSectionConfig.mk <$> .positional `module .name <*>
      ((some <$> .positional `section .name) <|> pure none)

/-- The leaves of highlighted code, in order. -/
partial def leaves : Highlighted → Array Highlighted
  | .seq xs => xs.flatMap leaves
  | .span _ c | .tactics _ _ _ c => leaves c
  | hl => #[hl]

/-- The first `n` leaves of highlighted code, its nesting kept, and the leaves left over. -/
partial def takeLeaves (n : Nat) : Highlighted → Highlighted × Nat
  | .seq xs => Id.run do
    let mut n := n
    let mut out := #[]
    for x in xs do
      if n == 0 then break
      let (x', n') := takeLeaves n x
      out := out.push x'
      n := n'
    return (.seq out, n)
  | .span info c => let (c', n') := takeLeaves n c; (.span info c', n')
  | .tactics info s e c => let (c', n') := takeLeaves n c; (.tactics info s e c', n')
  | hl => if n == 0 then (.seq #[], 0) else (hl, n - 1)

/-- Code without its trailing whitespace. -/
partial def trimEnd : Highlighted → Highlighted
  | .seq xs => Id.run do
    let mut xs := xs
    while h : xs.size > 0 do
      let last := trimEnd xs[xs.size - 1]
      if (leaves last).all fun | .text s => s.trimAscii.isEmpty | _ => false then
        xs := xs.pop
      else
        return .seq (xs.set! (xs.size - 1) last)
    return .seq xs
  | .text s => .text s.trimAsciiEnd.toString
  | .span info c => .span info (trimEnd c)
  | .tactics info s e c => .tactics info s e (trimEnd c)
  | hl => hl

/-- Code with at most one empty line in a row and none at the start. A line of spaces counts as
empty. The state is the number of line breaks since the last code, `none` at the start. -/
partial def collapseEmptyLines (hl : Highlighted) : Highlighted :=
  (go hl).run' none
where
  go : Highlighted → StateM (Option Nat) Highlighted
    | .text s => do
      let mut out := ""
      let mut spaces := ""
      for c in s.toList do
        if c == '\n' then
          spaces := ""
          match ← get with
          | none => pure ()
          | some n =>
            if n < 2 then out := out.push c
            set (some (n + 1))
        else if c == ' ' || c == '\t' then
          spaces := spaces.push c
        else
          out := out ++ spaces |>.push c
          spaces := ""
          set (some 0)
      -- Spaces at the end of a piece are the indentation of the code that follows.
      return .text (out ++ spaces)
    | .seq xs => .seq <$> xs.mapM go
    | .span info c => .span info <$> go c
    | .tactics info s e c => .tactics info s e <$> go c
    | hl => do set (some 0); return hl

/-- A theorem cut before its `:= sorry`; other code unchanged. -/
def cutSorry (hl : Highlighted) : Highlighted := Id.run do
  let ls := leaves hl
  let tokens := ls.zipIdx.filterMap fun
    | (.token t, i) => some (t.content, i)
    | _ => none
  for h : j in [1:tokens.size] do
    if tokens[j].1 == "sorry" && tokens[j - 1]!.1 == ":=" then
      return (takeLeaves tokens[j - 1]!.2 hl).1
  return hl

/-- The section of `items` named `sec`, as the indices of its first and last items, inside its
`section` and `end`; for `none`, the whole module. -/
def sectionBounds (items : Array ModuleItem') (sec : Option Name) : Except String (Nat × Nat) := do
  let some s := sec | return (0, items.size)
  let words (i : ModuleItem') : List String :=
    (" ".intercalate <| i.code.toList.filterMap fun
      | .highlighted hl => some hl.toString
      | _ => none).splitToList Char.isWhitespace |>.filter (!·.isEmpty)
  let some start := items.findIdx? fun i =>
      i.kind == ``Lean.Parser.Command.section &&
      (words i).dropWhile (· ∈ ["noncomputable", "public"]) == ["section", s.toString]
    | throw s!"No section `{s}`"
  let some stop := (items.extract (start + 1)).findIdx? fun i =>
      i.kind == ``Lean.Parser.Command.end &&
      (words i).take 2 == ["end", s.toString]
    | throw s!"No end of section `{s}`"
  return (start + 1, start + 1 + stop)

def hidden : List Name :=
  [``Lean.Parser.Module.header, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
    ``Lean.Parser.Command.namespace, ``Lean.Parser.Command.open,
    ``Lean.Parser.Command.set_option, ``Lean.Parser.Command.eoi]

/-- What a section shows: its module docs and code, in order, theorems cut, docstrings dropped. -/
def sectionItems (items : Array ModuleItem') (start stop : Nat) : Except String (Array ModuleItem') := do
  let mut out := #[]
  for item in items.extract start stop do
    if hidden.contains item.kind then continue
    let mut code := #[]
    for c in item.code do
      match c with
      | .highlighted hl => code := code.push (.highlighted (trimEnd (cutSorry hl)))
      | .modDoc doc =>
        unless doc.sections.isEmpty do throw "A module doc of a challenge section has headers"
        code := code.push c
      | .markdownModDoc .. =>
        throw "A module doc of a challenge section is in Markdown; set `doc.verso`"
      | .verso .. | .markdown .. => pure ()
    out := out.push { item with code }
  return out

/-- The blocks of the items of a literate export, as written by `sectionItems`: consecutive code
in one block. -/
def itemBlocks (json : String) (refs : List (String × String × Reference)) : Array (Block Manual) := Id.run do
  let mod := loadJsonString! json
  let mut out := #[]
  let mut code : Array Highlighted := #[]
  for item in mod.contents do
    for c in item.code do
      match c with
      | .highlighted hl => code := code.push hl
      | .modDoc doc =>
        out := flush out code
        code := #[]
        out := out ++ doc.text.map (resolveRemarks ∘ resolveCitations refs ∘ loadBlock)
      | _ => pure ()
  return flush out code
where
  flush (out : Array (Block Manual)) (code : Array Highlighted) : Array (Block Manual) :=
    if code.isEmpty then out
    else out.push <| loadBlock (.other (.highlighted <| trimEnd <| collapseEmptyLines <|
      .seq (code.toList.intersperse (.text "\n\n")).toArray) #[])

@[block_command]
def challengeSection : BlockCommandOf ChallengeSectionConfig
  | ⟨mod, sec?⟩ => do
    let json ← loadModuleJson "." mod.toString
    let litMod ← match loadJsonString json s!"literate export of {mod}" with
      | .ok m => pure m
      | .error e => throwError e
    let where_ := sec?.map (s!"section `{·}` of ") |>.getD ""
    let items ← match do
        let (start, stop) ← sectionBounds litMod.contents sec?
        sectionItems litMod.contents start stop with
      | .ok items => pure items
      | .error e => throwError m!"{e} in {where_}`{mod}`"
    let out := Json.compress <| Json.mkObj [
      ("module", toJson mod.toString), ("items", toJson (exportItems items)),
      ("images", toJson (#[] : Array String))]
    let markers := items.flatMap fun i => i.code.flatMap fun
      | .modDoc doc => doc.text.flatMap remarkMarkers
      | _ => #[]
    for m in markers do
      unless (remarkTitles.lookup m).isSome do
        throwError m!"Unknown remark marker `{m}` in {where_}`{mod}`; the markers are \
          {", ".intercalate (remarkTitles.map (s!"`{·.1}`"))}"
    let keys := items.flatMap fun i => i.code.flatMap fun
      | .modDoc doc => doc.text.flatMap citationKeys
      | _ => #[]
    let mut refs : Array Term := #[]
    for k in keys.toList.eraseDups do
      let ref ← try runWithOpenDecls (resolveReference (mkIdent k.toName))
        catch e => throwError m!"{e.toMessageData}, cited in {where_}`{mod}`"
      refs := refs.push (← ``(($(quote k), $(quote ref.toString), $(mkIdent ref))))
    ``(Lean.Doc.Block.other (Block.challengeUnit $(quote (unitName mod sec?)))
        (itemBlocks $(quote out) [$refs,*]))

end Vasuri

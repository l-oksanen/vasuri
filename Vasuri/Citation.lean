import VersoManual
import Vasuri.Unit

/-!
# Citations

A reference is a constant of type `Vasuri.Reference`. A citation of it renders as
"Saad (2003, Algorithm 9.1)", linked to its entry in the bibliography, `{bibliography}`, which
lists every reference of the module that declares them, as one unit, sorted by author and year;
each must be cited. A citation is written
`{citation saad2003}[Algorithm 9.1]` in the document and `[Algorithm 9.1](cite:saad2003)` in a
module doc shown by `{challengeSection}`. The locator of the role may be empty; that of the link
may not, since Lean's parser requires link text. The name is resolved
where the role or the command is used, so `open` applies, and an unknown name is an error.

Verso's own citations are not used: they have no entry type for books and ignore the locator.
-/

open Lean Elab Verso Doc Elab ArgParse
open Verso.Genre Manual
open Verso.Output Html
open Verso.Multi
open Verso.Genre.Manual.InlineLean.Scopes (runWithOpenDecls)

namespace Vasuri

structure Reference where
  authors : Array String
  title : String
  publisher : String
  year : Nat
  edition : Option String := none
deriving ToJson, FromJson, Repr, Inhabited, BEq

def Reference.lastNames (r : Reference) : String :=
  let last (a : String) := (a.splitOn " ").getLastD a
  match r.authors.toList with
  | [] => ""
  | [a] => last a
  | [a, b] => s!"{last a} and {last b}"
  | a :: _ => s!"{last a} et al."

/-- The HTML id of the bibliography entry of the reference with the given constant name. -/
def entryId (name : String) : Slug :=
  ("ref-" ++ "-".intercalate (name.toName.components.map (·.toString))).sluggify

/-- The references cited in the document, by constant name, recorded by the traverse pass. -/
def citedKey : Name := `Vasuri.cited

/-- The path of the page of the bibliography, recorded by the traverse pass. -/
def bibliographyKey : Name := `Vasuri.bibliography

inline_extension Inline.citation (name : String) (r : Reference) where
  data := toJson (name, r)
  traverse _ data _ := do
    let .ok ((name, r) : String × Reference) := fromJson? data
      | reportError s!"Bad citation data: {data.compress}"; pure none
    let cited : Json := match (← get).get? citedKey with
      | some (.ok j) => j
      | _ => Json.mkObj []
    if (cited.getObjVal? name).toOption.isNone then
      modify (·.set `Vasuri.cited (cited.setObjVal! name (toJson r)))
    pure none
  toTeX := none
  toHtml :=
    open Doc.Html.HtmlT in
    some fun go _id data content => do
      let .ok ((name, r) : String × Reference) := fromJson? data
        | reportError s!"Bad citation data: {data.compress}"; pure .empty
      let locator ← content.mapM go
      let text : Html :=
        if content.isEmpty then Lean.Html.text s!"{r.lastNames} ({r.year})"
        else Lean.Html.text s!"{r.lastNames} ({r.year}, " ++ Lean.Html.seq locator ++
          Lean.Html.text ")"
      match (← state).get? bibliographyKey with
      | some (.ok (path : Path)) =>
        let link : Link := { path, htmlId := entryId name }
        pure html%{<a class="citation" href={link.link} title={r.title}>{text}</a>}
      | _ =>
        reportError s!"Citation of `{name}` in a document without `\{bibliography}`"
        pure text

def Reference.html (r : Reference) (id : Slug) : Html :=
  let edition := r.edition.map (s!", {·} edition") |>.getD ""
  let authors := ", ".intercalate r.authors.toList
  html%{
    <p class="reference" id={id.toString}>
      {Lean.Html.text s!"{authors}. "}<em>{Lean.Html.text r.title}</em>
      {Lean.Html.text s!"{edition}. {r.publisher}, {r.year}."}
    </p>}

block_extension Block.bibliography (refs : Array (String × Reference)) where
  data := toJson refs
  traverse _ _ _ := do
    let path ← (·.path) <$> read
    match (← get).get? bibliographyKey with
    | some (.ok (path' : Path)) =>
      unless path' == path do reportError "More than one `{bibliography}`"
    | _ => modify (·.set `Vasuri.bibliography path)
    pure none
  toTeX := none
  toHtml :=
    open Doc.Html.HtmlT in
    some fun _goI _goB _id data _ => do
      let .ok (refs : Array (String × Reference)) := fromJson? data
        | reportError s!"Bad bibliography data: {data.compress}"; pure .empty
      let cited : Array String := match (← state).get? citedKey with
        | some (.ok (j : Json)) => match j.getObj? with
          | .ok o => o.toArray.map (·.1)
          | .error _ => #[]
        | _ => #[]
      for (name, _) in refs do
        unless cited.contains name do reportError s!"Reference `{name}` is never cited"
      for name in cited do
        unless refs.any (·.1 == name) do
          reportError s!"`{name}` is cited but not in the bibliography's module"
      let sorted := refs.qsort fun (_, a) (_, b) =>
        ((compare a.lastNames b.lastNames).then <|
          (compare a.year b.year).then (compare a.title b.title)) == .lt
      pure <| Lean.Html.seq <| sorted.map fun (name, r) => r.html (entryId name)

/-- The constant of type `Reference` that the identifier names where it is used. -/
def resolveReference {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] [MonadLiftT CoreM m]
    [MonadResolveName m] [MonadInfoTree m] [MonadOptions m] [MonadLog m] [AddMessageContext m]
    (id : Ident) : m Name := do
  let name ← try realizeGlobalConstNoOverloadWithInfo id
    catch _ => throwErrorAt id m!"No reference `{id.getId}`"
  let some info := (← getEnv).find? name | throwErrorAt id m!"No reference `{id.getId}`"
  unless info.type.isConstOf ``Reference do
    throwErrorAt id m!"`{name}` is not a `{``Reference}`"
  return name

structure CitationConfig where
  ref : Ident

instance {m : Type → Type} [Monad m] [MonadError m] : FromArgs CitationConfig m where
  fromArgs := CitationConfig.mk <$> .positional `ref .ident

@[role]
def citation : RoleExpanderOf CitationConfig
  | ⟨ref⟩, content => do
    let name ← runWithOpenDecls (resolveReference ref)
    ``(Lean.Doc.Inline.other (Inline.citation $(quote name.toString) $(mkIdent name))
        #[$(← content.mapM elabInline),*])

structure BibliographyConfig where
  module : Name

instance {m : Type → Type} [Monad m] [MonadError m] : FromArgs BibliographyConfig m where
  fromArgs := BibliographyConfig.mk <$> .positional `module .name

/-- `{bibliography M}` lists every reference declared in module `M`, as one unit: the references
are read, and attested, as a whole. Every one must be cited, and nothing else may be. -/
@[block_command]
def bibliography : BlockCommandOf BibliographyConfig
  | ⟨mod⟩ => do
    let env ← getEnv
    let some idx := env.getModuleIdx? mod | throwError m!"Module `{mod}` is not imported"
    let names := env.header.moduleData[idx.toNat]!.constNames.filter fun n =>
      (env.find? n).any (·.type.isConstOf ``Reference)
    let refs ← names.mapM fun n => ``(($(quote n.toString), $(mkIdent n)))
    ``(Lean.Doc.Block.other (Block.challengeUnit $(quote (unitKey mod none)) $(quote (unitName mod none))
        $(quote (← unitHashFile)))
        #[Lean.Doc.Block.other (Block.bibliography #[$refs,*]) #[]])

/-- The blocks with each link `[locator](cite:key)` turned into a citation. `refs` gives, for each
key as written, the name of its constant and its reference. -/
partial def resolveCitations (refs : List (String × String × Reference)) :
    Block Manual → Block Manual
  | .para xs => .para (xs.map inl)
  | .ul items => .ul (items.map fun i => ⟨i.contents.map (resolveCitations refs)⟩)
  | .ol n items => .ol n (items.map fun i => ⟨i.contents.map (resolveCitations refs)⟩)
  | .dl items => .dl (items.map fun i => ⟨i.term.map inl, i.desc.map (resolveCitations refs)⟩)
  | .blockquote xs => .blockquote (xs.map (resolveCitations refs))
  | .concat xs => .concat (xs.map (resolveCitations refs))
  | .other b xs => .other b (xs.map (resolveCitations refs))
  | b => b
where
  inl : Inline Manual → Inline Manual
    | .link xs url =>
      match url.dropPrefix? "cite:" |>.bind (fun k => refs.lookup k.toString) with
      | some (name, r) => .other (Inline.citation name r) (xs.map inl)
      | none => .link (xs.map inl) url
    | .emph xs => .emph (xs.map inl)
    | .bold xs => .bold (xs.map inl)
    | .footnote n xs => .footnote n (xs.map inl)
    | .concat xs => .concat (xs.map inl)
    | .other i xs => .other i (xs.map inl)
    | i => i

/-- The keys of the links `[locator](cite:key)` in the blocks. -/
partial def citationKeys {i b : Type} : Lean.Doc.Block i b → Array String
  | .para xs => xs.flatMap inl
  | .ul items | .ol _ items => items.flatMap (·.contents.flatMap citationKeys)
  | .dl items => items.flatMap fun i => i.term.flatMap inl ++ i.desc.flatMap citationKeys
  | .blockquote xs | .concat xs | .other _ xs => xs.flatMap citationKeys
  | _ => #[]
where
  inl : Lean.Doc.Inline i → Array String
    | .link xs url =>
      (url.dropPrefix? "cite:" |>.map (#[·.toString])).getD #[] ++ xs.flatMap inl
    | .emph xs | .bold xs | .footnote _ xs | .concat xs | .other _ xs => xs.flatMap inl
    | _ => #[]

end Vasuri

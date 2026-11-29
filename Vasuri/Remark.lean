import VersoManual

/-!
# Remarks

In a module doc shown by `{challengeSection}`, a block quote whose first paragraph begins with a
marker, bold text in capitals, is a remark:

```
> **FIX** The solver counts the iteration that breaks down. …
  (further lines and paragraphs of the quote are indented)
```

It is shown as a box headed by the title of its marker:

* `FIX`: "Suggested upstream fix", a fix to the code under review;
* `LITERATURE`: "Comparison with literature".

Any other marker is an error. A block quote that does not begin with a marker is an ordinary
quote. Remarks belong in the files under review, next to what they are about, so the document's
own text has none.
-/

open Lean Verso Doc
open Verso.Genre Manual
open Verso.Output Html

namespace Vasuri

/-- The markers of the remarks, with their titles. -/
def remarkTitles : List (String × String) :=
  [("FIX", "Suggested upstream fix"), ("LITERATURE", "Comparison with literature")]

/-- Whether bold text is a marker: capital letters, with spaces and hyphens. -/
def isMarker (s : String) : Bool :=
  s.any Char.isUpper && s.all fun c => c.isUpper || c == ' ' || c == '-'

/-- The marker that begins the contents of a block quote, and the contents without it. -/
def splitMarker {i b : Type} (xs : Array (Lean.Doc.Block i b)) :
    Option (String × Array (Lean.Doc.Block i b)) := do
  let .para ys ← xs[0]? | none
  let .bold #[.text m] ← ys[0]? | none
  unless isMarker m do none
  let mut rest := ys.extract 1
  while h : rest.size > 0 do
    match rest[0] with
    | .linebreak _ => rest := rest.extract 1
    | .text t =>
      let t' := t.trimAsciiStart.toString
      if t'.isEmpty then rest := rest.extract 1 else rest := rest.set! 0 (.text t'); break
    | _ => break
  return (m, (if rest.isEmpty then #[] else #[.para rest]) ++ xs.extract 1)

/-- The markers of the remarks in the blocks. -/
partial def remarkMarkers {i b : Type} : Lean.Doc.Block i b → Array String
  | .blockquote xs =>
    match splitMarker xs with
    | some (m, rest) => #[m] ++ rest.flatMap remarkMarkers
    | none => xs.flatMap remarkMarkers
  | .ul items | .ol _ items => items.flatMap (·.contents.flatMap remarkMarkers)
  | .dl items => items.flatMap (·.desc.flatMap remarkMarkers)
  | .concat xs | .other _ xs => xs.flatMap remarkMarkers
  | _ => #[]

def remarkCss : String := "
.remark {
  border-left: 0.25em solid #888;
  background: rgba(128, 128, 128, 0.08);
  padding: 0.1em 1em;
  margin: 1em 0;
}
.remark > .remark-title {
  font-weight: bold;
}
"

block_extension Block.remark (title : String) where
  data := toJson title
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [remarkCss]
  toHtml :=
    open Doc.Html.HtmlT in
    some fun _goI goB _id data contents => do
      let .ok (title : String) := fromJson? data
        | reportError s!"Bad remark data: {data.compress}"; pure .empty
      pure html%{
        <div class="remark">
          <p class="remark-title">{Lean.Html.text title}</p>
          {← contents.mapM goB}
        </div>}

/-- The blocks with each remark turned into a box headed by its title. The markers are checked
beforehand (`remarkMarkers`); a quote with an unknown one stays a quote. -/
partial def resolveRemarks : Block Manual → Block Manual
  | .blockquote xs =>
    match splitMarker xs |>.bind fun (m, rest) => (remarkTitles.lookup m).map (·, rest) with
    | some (title, rest) => .other (Block.remark title) (rest.map resolveRemarks)
    | none => .blockquote (xs.map resolveRemarks)
  | .ul items => .ul (items.map fun i => ⟨i.contents.map resolveRemarks⟩)
  | .ol n items => .ol n (items.map fun i => ⟨i.contents.map resolveRemarks⟩)
  | .dl items => .dl (items.map fun i => ⟨i.term, i.desc.map resolveRemarks⟩)
  | .concat xs => .concat (xs.map resolveRemarks)
  | .other b xs => .other b (xs.map resolveRemarks)
  | b => b

end Vasuri

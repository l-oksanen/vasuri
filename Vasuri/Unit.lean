import VersoManual

/-!
# Units on the page

What `{challengeSection}` shows is a unit, the part of the challenge a reviewer signs off. It is
set apart on the page: a badge in the left margin at its start names it, hovering over the badge
draws a bar in the margin along the whole unit, and clicking the badge keeps the bar until
something else is clicked. Clicking also copies the command that attests the unit,
`runko attest UNIT HASH`, with the unit's hash read when the page is rendered from the file
runko writes (option `vasuri.unitHashes`). The left margin of the page is widened to make room for
them.

`Block.allUnitsShown` checks, once the document has been traversed, that the units shown of a
library are exactly those `{allUnitsShown}` found in its modules, each shown once.
-/

open Lean Verso Doc
open Verso.Genre Manual
open Verso.Output Html

namespace Vasuri

def unitCss : String := "
:root {
  --vasuri-margin: 2.5rem;
}
body .content-wrapper {
  padding-left: var(--vasuri-margin);
}
.challenge-unit {
  position: relative;
}
.challenge-unit > .unit-badge {
  position: absolute;
  left: calc(0.4rem - var(--vasuri-margin));
  top: 0.15rem;
  width: 1rem;
  height: 1rem;
  padding: 0;
  border: 1px solid #888;
  border-radius: 50%;
  background: transparent;
  color: #666;
  font-size: 0.7rem;
  line-height: 0.9rem;
  text-align: center;
  cursor: pointer;
}
.challenge-unit::before {
  content: '';
  position: absolute;
  left: -0.65rem;
  top: 0;
  bottom: 0;
  width: 0.2rem;
  border-radius: 0.1rem;
  background: transparent;
}
.challenge-unit:has(> .unit-badge:hover)::before,
.challenge-unit.unit-pinned::before {
  background: #4a7fd0;
}
.challenge-unit:has(> .unit-badge:hover) > .unit-badge,
.challenge-unit.unit-pinned > .unit-badge {
  border-color: #4a7fd0;
  color: #4a7fd0;
}
"

def unitJs : String := "
document.addEventListener('click', (event) => {
  const badge = event.target.closest('.unit-badge');
  const unit = badge ? badge.closest('.challenge-unit') : null;
  for (const pinned of document.querySelectorAll('.challenge-unit.unit-pinned')) {
    if (pinned !== unit) pinned.classList.remove('unit-pinned');
  }
  if (!unit) return;
  unit.classList.toggle('unit-pinned');
  const command = badge.dataset.command;
  const copied = () => {
    badge.textContent = '✓';
    setTimeout(() => { badge.textContent = '§'; }, 1000);
  };
  const fallback = () => window.prompt('Copy the command', command);
  if (navigator.clipboard) navigator.clipboard.writeText(command).then(copied, fallback);
  else fallback();
});
"

register_option vasuri.unitHashes : String := {
  defValue := "../.lake/build/runko/units.json"
  descr := "The file of the units' hashes that runko writes, relative to the document's package"
}

/-- The file of the units' hashes, as an absolute path. -/
def unitHashFile {m : Type → Type} [Monad m] [MonadOptions m] [MonadLiftT IO m] : m String := do
  return ((← (IO.currentDir : IO _)) / vasuri.unitHashes.get (← getOptions)).normalize.toString

/-- The name of a unit as the reader sees it: the module's path below the root of its library,
and the section after `#`, as in `KrylovMethod/CG#Iterates`. -/
def unitName (mod : Name) (sec? : Option Name) : String :=
  let path := match mod.components with
    | [m] => [m]
    | _ :: ms => ms
    | [] => []
  "/".intercalate (path.map (·.toString)) ++ (sec?.map (s!"#{·}") |>.getD "")

/-- The key of a unit: its module and the section after `#`, as in
`Challenge.KrylovMethod.CG#Iterates`. -/
def unitKey (mod : Name) (sec? : Option Name) : String :=
  mod.toString ++ (sec?.map (s!"#{·}") |>.getD "")

/-- The units shown in the document, recorded by the traverse pass: for each key, the ids of the
blocks that show it. -/
def shownKey : Name := `Vasuri.shownUnits

block_extension Block.challengeUnit (key : String) (name : String) (hashFile : String) where
  data := toJson (key, name, hashFile)
  traverse id data _ := do
    let .ok ((key, _, _) : String × String × String) := fromJson? data
      | reportError s!"Bad unit data: {data.compress}"; pure none
    let shown : Json := match (← get).get? shownKey with
      | some (.ok j) => j
      | _ => Json.mkObj []
    let ids : Array Json := (shown.getObjValAs? (Array Json) key).toOption.getD #[]
    unless ids.contains (toJson id) do
      modify (·.set `Vasuri.shownUnits (shown.setObjVal! key (toJson (ids.push (toJson id)))))
    pure none
  toTeX := none
  extraCss := [unitCss]
  extraJs := [unitJs]
  toHtml :=
    open Doc.Html.HtmlT in
    some fun _goI goB _id data contents => do
      let .ok ((_, name, hashFile) : String × String × String) := fromJson? data
        | reportError s!"Bad unit data: {data.compress}"; pure .empty
      let hashes : Except IO.Error String ← (IO.FS.readFile hashFile).toBaseIO
      let hash? : Option String := do
        let j ← (Json.parse (← hashes.toOption)).toOption
        (j.getObjValAs? String name).toOption
      let (title, command) := match hash? with
        | some h => (s!"{name} {h}", s!"runko attest {name} {h}")
        | none => (s!"{name} (no hash: run runko gen)", s!"runko attest {name}")
      pure html%{
        <div class="challenge-unit">
          <button class="unit-badge" type="button" title={title} aria-label={s!"Unit {name}"}
            data-command={command}>
            {Lean.Html.text "§"}
          </button>
          {← contents.mapM goB}
        </div>}

block_extension Block.allUnitsShown (root : String) (expected : Array String) where
  data := toJson (root, expected)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Doc.Html.HtmlT in
    some fun _goI _goB _id data _ => do
      let .ok ((root, expected) : String × Array String) := fromJson? data
        | reportError s!"Bad unit data: {data.compress}"; pure .empty
      let shown : Array (String × Nat) := match (← state).get? shownKey with
        | some (.ok (j : Json)) => match j.getObj? with
          | .ok o => o.toArray.map fun ⟨k, v⟩ => (k, (v.getArr?.toOption.map (·.size)).getD 0)
          | .error _ => #[]
        | _ => #[]
      let underRoot (k : String) := k == root || k.startsWith (root ++ ".")
      for k in expected do
        unless shown.any (·.1 == k) do reportError s!"Unit `{k}` is not shown in the document"
      for (k, n) in shown do
        if underRoot k && !expected.contains k then
          reportError s!"`{k}` is shown, but is not a unit of `{root}`"
        if underRoot k && n > 1 then reportError s!"Unit `{k}` is shown {n} times"
      pure .empty

end Vasuri

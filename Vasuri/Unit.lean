import VersoManual

/-!
# Units on the page

What `{challengeSection}` shows is a unit, the part of the challenge a reviewer signs off. It is
set apart on the page: a badge in the left margin at its start names it, hovering over the badge
draws a bar in the margin along the whole unit, and clicking the badge keeps the bar until
something else is clicked. The left margin of the page is widened to make room for them.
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
  if (unit) unit.classList.toggle('unit-pinned');
});
"

/-- The name of a unit as the reader sees it: the module's path below the challenge's root, and
the section after `#`, as in `KrylovMethod/CG#Iterates`. -/
def unitName (mod : Name) (sec? : Option Name) : String :=
  let path := match mod.components with
    | [m] => [m]
    | _ :: ms => ms
    | [] => []
  "/".intercalate (path.map (·.toString)) ++ (sec?.map (s!"#{·}") |>.getD "")

block_extension Block.challengeUnit (name : String) where
  data := toJson name
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [unitCss]
  extraJs := [unitJs]
  toHtml :=
    open Doc.Html.HtmlT in
    some fun _goI goB _id data contents => do
      let .ok (name : String) := fromJson? data
        | reportError s!"Bad unit data: {data.compress}"; pure .empty
      pure html%{
        <div class="challenge-unit">
          <button class="unit-badge" type="button" title={name} aria-label={s!"Unit {name}"}>
            {Lean.Html.text "§"}
          </button>
          {← contents.mapM goB}
        </div>}

end Vasuri

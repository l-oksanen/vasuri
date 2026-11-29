# vasuri

Tools for [Verso](https://github.com/leanprover/verso) documents in the `Manual` genre, for
documenting Lean code that is reviewed through a challenge: Lean files that state the theorems
with `sorry`, checked against a solution by `lake comparator`.

- `{challengeSection M S}` shows section `S` of module `M` whole, in source order: its Verso
  module docs (`doc.verso`) as prose and its other commands, `variable` lines included, as
  highlighted code. Theorems are cut before `:= sorry`; `section`, `end`, `namespace`, `open`,
  `set_option` and declaration docstrings are not shown. `{challengeSection M}` shows a module
  without named sections. The module is read through Verso's literate export, so the document's
  workspace must require the module's package.
- `{citation saad2003}[Algorithm 9.1]` cites a reference, a constant of type `Vasuri.Reference`,
  and renders as "Saad (2003, Algorithm 9.1)", linked to its entry in `{bibliography}`, which
  lists every reference cited. In a module doc shown by `{challengeSection}`, the same citation is
  the link `[Algorithm 9.1](cite:saad2003)`.
- `{mathDocstring N}` is Verso's `{docstring N}` with `$…$` in the Markdown read as math, as
  doc-gen4 reads it.

## Use

Require vasuri next to Verso, at the same Lean version (v4.36.0):

```toml
[[require]]
name = "vasuri"
git = "https://github.com/l-oksanen/vasuri"
rev = "main"
```

and in the document:

```lean
import Vasuri
open Vasuri
```

A reference:

```lean
def saad2003 : Vasuri.Reference where
  authors := #["Yousef Saad"]
  title := "Iterative Methods for Sparse Linear Systems"
  publisher := "SIAM"
  year := 2003
  edition := some "2nd"
```

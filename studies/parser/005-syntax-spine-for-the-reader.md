# Study 005 — a syntax spine for the reader (tree-sitter, offline)

Date: 2026-12-09 · Companion to [004 — fln-parse on the port](004-fln-parse-on-the-fltforhuman-port.md)
· Target consumer: the `proofread` reader (`~/proj/edgar/flt/tools/proofread`) and, by
extension, any display path built on statement text

## Verdict

The reader's source layer is a line-oriented regex scanner. That is the right tool for
experiments and the wrong tool to keep patching while reading mathematics: every Lean form it
does not know costs a parser edit, and the failures are silent. Two concrete examples measured
on the port:

- `open Foo in theorem t : True := trivial` (declaration nested on the same line) — the
  scanner returns **zero** declarations, because it only matches a declaration keyword that
  starts a line. Same for `set_option … in theorem …`. The port already has 10 lines of this
  shape, and each one is invisible to the scanner.
- indented `mutual` members — missed, for the same reason.

The robust shape is not "a better regex" and not another handwritten grammar. It is a
**tree-sitter syntax spine produced offline**, plus the existing scanner kept as a narrow
guard for scope boundaries, plus the atom/view catalogs left exactly where they are. The
division of labour is the whole point:

| job | owner | changes when |
|---|---|---|
| syntax: what is a declaration, where does it start and end, what is in scope | tree-sitter, one pinned grammar | almost never |
| scope boundaries lost when a file degenerates to one `ERROR` (§3) | column-0 lexical guard | never |
| display: `U_ℓ`, `Γ_H(M)`, `!![1, j; 0, p]` | `annotations/*.json` (data) | whenever a reading is decided |
| meaning: types, instances, implicit args, section variables | the Lean statement DB, later | separately |

The maintenance win is the last two rows: display fixes become catalog rows, not parser code.
A reader working through FLT should never be editing `selection.py` to make a matrix show up.

## 1. Why the regex layer is fine for experiments and bad for use

`lean_source.parse()` is explicitly conservative: declarations at column 0, comments and
strings blanked, `namespace`/`section`/`mutual`/`end` tracked with dotted-`end` support. It is
small, fast, dependency-free, and it handles the common shapes correctly — dotted `end`,
two-frame `<namespace A><namespace B>…end A.B`, attrs and modifiers.

But three structural facts of Lean source do not fit a line scanner, and each one is a silent
loss rather than an error:

1. **Commands that wrap a declaration on the same line** (`open … in`, `set_option … in`,
   `variable … in`, `section … in`). The declaration keyword is not at column 0, so no card
   exists for that declaration. 10 same-line occurrences in `lean/FLTForHuman` today.
2. **Blocks whose members are indented** (`mutual`). The members are real top-level
   declarations; the scanner's column-0 rule cannot see them.
3. **Scope state that is not a bracket**: `variable`, `open scoped`, `include`/`omit`,
   `attribute` — the scanner treats them as "commands that end the previous declaration"
   and keeps no state, so the reader cannot say which variables or opens are live at an
   offset. That is the state a reading panel actually needs when it shows `U_ℓ f` and wants to
   name the variables the operator is applied over.

The scanner is also the layer that has to survive a red tree, and it does: it never fails,
which is a real virtue and the reason it stays as the guard in §3.

## 2. What the tree gives, on exactly those cases

Measured with the native tree-sitter Lean driver from study 003 (grammar `Julian/tree-sitter-lean`
@ `916c44f`). Each construct the scanner drops has a direct node:

| source | tree |
|---|---|
| `open Foo in theorem t1 : True := trivial` | `(open namespace: (identifier) body: (declaration (theorem …)))` |
| `set_option maxHeartbeats 1000 in theorem t2 : …` | `(set_option name: … value: … body: (declaration …))` |
| `mutual` + indented `def`s | `(mutual)` then the `def` declarations as siblings |
| `∑ i ∈ s, f i` | `(big_op_binder (binders …) (app …) body: …)` |
| `∫ x in a..b, f x` | `(big_op_binder (binders …) (app …) body: …)` plus `rest_pat` |
| `variable {k : ℕ} [Fact k.Prime] (f : ℕ → ℕ)` | `(variable (implicit_binder name: … type: …) (instance_binder …) (explicit_binder …))` |
| `namespace A.B` / `section S` / `end A.B` | `(namespace name: …)`, `(section name: …)`, `(end name: …)` — flat commands |

The `variable` row is the one the reader cannot reconstruct by regex: binder *kinds* (implicit,
instance, explicit) with name and type spans come straight out of the tree.

What the tree does **not** give:

- **Nesting for scopes.** `namespace`/`section`/`end` are siblings, not containers, because
  Lean's scopes are commands, not brackets. Scope extents stay a sequential walk over command
  nodes — but now over an exact command list with spans instead of over lines.
- **Matrix literals.** `!![1, 2; 3, 4]` parses as `(unary_op (unary_op (list_lit … (ERROR
  (num_lit)))))`: the `!!` is read as two prefixes and the `;` row separator is an `ERROR`.
  Across the port **279 statements contain `!![`, all 279 are flagged, and 0 lose text**. A
  matrix display must stay a `views.json` entry; deriving it from the tree is not possible.
- **Notation semantics.** `∑` is structured, but that `U_ℓ` is the Hecke operator is the
  atom catalog's knowledge, not the grammar's.

## 3. The failure that decides the architecture: whole-file errors

Error tolerance is real, but it is local, and the failure that matters is not a bad line. A
*localized* error is cheap — a proof body of `this is not lean ((( ]]]` yields one `ERROR`
node, and the following declaration and the closing `end` survive. I checked that first, and
it is fine.

What is not fine is that some files degenerate: the grammar wraps the entire file in one
`ERROR`. Measured on a known case from study 003,
`lean/FLTForHuman/AutomorphicForm/Adelic/PeterssonSlabPairing.lean` (81 KB):

| | count |
|---|---|
| column-0 `namespace`/`section`/`end` commands in the source | **23** |
| `namespace` nodes in the tree | 1 |
| `section` nodes in the tree | 2 |
| `end` nodes in the tree | **0** |
| declarations from `--json` | **0** |

Study 003 counted three files like this and 152 files that differ from the lexical baseline.
Chunked `--resync` recovers the declarations (78/78 here), but each chunk is parsed alone, so
the chunk's namespace stack is gone as well.

Therefore neither layer is authoritative, and the rule has to be stated explicitly:

> **Declarations and command bodies** come from the tree — whole-file first, per-chunk
> (`--resync`) when the file is one `ERROR`.
> **Scope events** come from the tree when the tree's events are intact (they close at EOF and
> every declaration sits inside an open scope); otherwise from the lexical column-0 scan. A
> resync-recovered declaration always takes its scope from the lexical scan.

The lexical guard is ~30 lines: walk the source with comments and strings blanked, record
`(kind, name, offset)` for `namespace`, `section`, `mutual`, `end`, `noncomputable section`. It
never needs to understand a declaration, so it does not grow with Lean syntax. That is the
whole maintenance argument: one small scanner that is *finished*, instead of a declaration
parser that is never finished.

## 4. The artifact: `fln-spine/1`

One JSON document per source file, produced offline, cached by source hash. The reader consumes
it as an optional layer and falls back to `lean_source` when it is missing or stale.

```json
{
  "format": "fln-spine/1",
  "grammar": {"repo": "Julian/tree-sitter-lean", "commit": "916c44f"},
  "source": {"sha256": "…", "bytes": 3070},
  "scopes": [
    {"kind": "namespace", "name": "Outer.Inner", "start": 0, "end": 780}
  ],
  "contexts": [
    {"at": 0,    "namespace": "Outer.Inner", "sections": [], "variables": []},
    {"at": 120,  "namespace": "Outer.Inner", "sections": ["S"],
     "variables": [{"kind": "explicit", "name": "m", "type": "ℕ", "start": 210, "end": 218}]}
  ],
  "declarations": [
    {"kind": "theorem", "name": "a", "qualified": "Outer.Inner.a",
     "start": 140, "end": 260,
     "statement_start": 154, "statement_end": 210,
     "proof_start": 214, "proof_end": 260,
     "statement_has_error": false, "text_complete": true,
     "recovered": "whole-file", "scope_source": "tree",
     "doc": "…"}
  ],
  "opens": [{"at": 60, "text": "open scoped Polynomial", "scoped": true, "until": 780}],
  "attributes": [{"at": 300, "text": "@[simp]", "target": "…"}],
  "errors": [{"kind": "ERROR", "start": 410, "end": 470, "inside": "declaration"}],
  "flags": {"has_error": true, "scope_reconciled": true}
}
```

Contract points:

- **Offsets are UTF-8 byte offsets into the file**, never rows or columns; the consumer slices
  with them and never re-encodes.
- **`qualified` is advisory.** The spine does not resolve names; it applies the enclosing
  namespace stack, which is all the reader's fallback needs. `sourceindex.py` keeps owning
  name resolution.
- **`contexts` is a monotone sequence.** `context(offset)` = the last entry with `at <=
  offset`. This is the whole "what is in scope here" API.
- **`text_complete` is computed, not inferred.** The producer checks that the extracted
  statement slice equals the source slice and that the bytes after `statement_end` are `:=` or
  `where`; anything else is `false` and the consumer keeps the text and marks the statement
  untrustworthy (study 003: 1.25% of statements; 182 of 254 losses were silent).
- **Every declaration records its provenance**: `recovered` is `whole-file` or `resync`, and
  `scope_source` is `tree` or `lexical` (§3). A consumer that needs scope must check the flag
  rather than assume the tree supplied it.
- **`errors` is part of the contract.** The consumer must not turn a tree node inside an
  `ERROR` region into a clickable structure; it renders text and atoms instead.
- **No macros, no elaboration, no names.** The spine is a syntax projection, so a red tree, a
  stale olean or a missing mathlib are all irrelevant to it.

## 5. What the reader does with it

Three call sites, all small:

1. **`context(offset)`** replaces the scanner's scope lookups: the namespace chain, the
   section chain, and the live `variable` binders with their kinds — for the environment note
   and for showing which variables a reading binds.
2. **Selection expansion** (`selection.py`): use node spans where the tree has them
   (`big_op_binder` for `∑`/`∫`, application spines for atom argument matching, `open`/`set_option`
   bodies) and fall back to balanced-group scanning inside `ERROR` regions. The atom matcher's
   "parse `len(args)` arguments" step is exactly an application-spine question.
3. **Cards** (`lean_source` consumers): take `declarations` from the spine when present, which
   fixes the same-line `… in <decl>` and `mutual` holes without touching the regex.

Atoms, views and composition stay untouched. That is deliberate: the display decisions are
data, and the point of the spine is that syntax stops being data.

## 6. Cost and rollout

- **Producer**: ~100–150 lines in the already-built native driver, walking named nodes and
  emitting spans; the current JSON exposes declaration fields only, so this is an extension,
  not a new tool. Throughput stays at a few milliseconds per file; the 1,630-module port is
  one short batch, and a single file can be rebuilt on demand.
- **Consumer**: an optional loader plus the three call sites above; no new runtime dependency
  (the host stays stdlib-only, the artifact is JSON).
- **Order**: (1) producer + schema + reconciliation, validated against `lean_source` on the
  whole port — the reconciliation rule is the only risky part, so it gets the test corpus;
  (2) `context()`; (3) declarations from the spine; (4) selection spans last, since it is the
  only step that changes click behaviour.
- **Validation**: for every file, assert the tree's namespace stack and the lexical guard's
  agree at EOF and at every declaration start; report disagreements as data, never as a crash.
  Expect and accept the whole-file-`ERROR` files (§3): for those the guard is the only source of
  scope and `recovered: resync` must be set on every declaration. The port is the fixture:
  1,630 modules, 20k+ declarations.
- **Revisit when**: the grammar is bumped (re-pin, re-validate — recovery behaviour can move
  between grammar versions, study 003 §3 measured exactly that), or the Lean statement DB
  lands (then the spine keeps syntax and the DB supplies meaning; nothing here conflicts).

## 7. What this explicitly does not buy

- It does not make `∑`/`U_ℓ`/`!![…]` *readable*; that is the atom and view catalogs.
- It does not supply the semantic facts the reader is missing (section variables, instances,
  implicit arguments, local hypotheses). Those need the elaborator — the Lean statement DB —
  and `fln-parse` is not a substitute for them until it can read the port's import syntax
  (study 004 §8).
- It does not remove the need for a display fallback on flagged statements. 7.0% of statements
  carry a parse error and the matrix literal is one of them; the reader keeps a text path.

## 8. Reproduction

The tree excerpts above come from the native driver of study 003 (`--tree-root`, `--json`,
`--errors`) on ad-hoc files; the scanner cases come from calling `lean_source.parse()` directly
on the same snippets. The whole-file-`ERROR` table is `--tree-root | grep -oE
"\((namespace|section|end)"` on `AutomorphicForm/Adelic/PeterssonSlabPairing.lean`, compared
with the file's 23 column-0 scope commands. The port counts (`10` same-line `… in <decl>` lines, `279` statements
containing `!![`, `279/279` flagged, `0` text losses) are from `lean/FLTForHuman`; the 7.0%,
98.75% and 1.25% figures are study 003's whole-port measurements.

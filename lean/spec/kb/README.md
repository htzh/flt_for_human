# `kb` — the mechanical data behind reading one ported statement

The port changes every day, so there is no exported database here. This directory
is a **producer**: it parses the port once, caches the result under the workspace's
gitignored `tmp/kb/`, and writes the data a consumer needs in order to read a
statement.

Everything it writes is a function of the ported Lean alone. Build twice on the
same tree and the bytes are the same. There are no hand-written tables, no network
access, and nothing outside this repository is read. Notation, glosses, roles and
prose are decisions about *how a reading presents itself*; they live with the
consumer, not here.

## What it emits

`build` writes the first three rows below; `seed` writes the fourth.

| file | one row | what it is for |
|---|---|---|
| `statements.tsv` | a declaration | `file, line, end, kind, private, name, nhash, signature`; the corpus every lookup starts from |
| `specpins.tsv` | a `spec-pin:` header | port module → the pin source it names; the mechanical half of "which pin file is homed where" |
| `references.tsv` | a project name | how many statements mention it; the impact order for any later annotation |
| `seed-glosses.tsv` | a `/--` docstring | one-sentence candidates, already ordered by that impact |

The corpus is what makes a reading cheap: 48,469 declarations in 1,661 modules,
16 MB, **9.3 s cold and ~0.4 s warm**. The parser (`spec/lean_parser.py`, through
`spec/statement_db.py`) is the checker's own, so the corpus cannot disagree with
the checker about which declarations exist or what their statement hashes are.

`references.tsv` is a byproduct of the same parse: a name mentioned by the
statements of 3,000 declarations is worth explaining before one mentioned once.

## The library

The same module is the mechanical half of a reading, for a consumer to import:

- `Corpus` — name lookup under enclosing namespaces, and the body as written (the
  corpus stores statements, so a body comes from the source);
- `skeleton` — binders, conclusion and top-level conjuncts of one signature;
- `idents`, `ns_of`, `resolve_in` — the text-level name helpers;
- `load_references` — the impact order;
- `pin_row` — the pin's own row for a statement the port has not written;
- `seed_rows` — the docstring candidates, by impact.

## Do we already have this pin declaration? (`status.py`)

`build` says what the port contains. `status.py` joins that against the pin corpus,
which is the question a porting review starts with:

| file | one row | what it is for |
|---|---|---|
| `pin-status.tsv` | a canonical pin declaration | `pin_name pin_path pin_line pin_kind pin_flags pin_nhash pin_lines match same_stmt port_name port_path port_line port_nhash shelf body alts wired` |

`match` is `exact` (the checker's statement hash is equal), `name` (same full name,
statement may have been generalised), `last` (the last name only — the dependency
tools' heuristic, a signal and not identity), or `none`. `shelf` says whether the
match is on the `Reserve/` shelf, and `body` says whether the port body still
contains `sorry`. `importers` counts the port modules that import the matched one,
so a `0` marks a declaration that is in the tree but has no consumer yet (scratch
files under `lean/tmp/` are not counted). `wired`
lists the port modules whose `spec-pin:` header names the pin path. The `P2M/Sol`
proof packages repeat the `Definitions/`/`Theorems/` statements under a prefixed
name, so they are skipped unless `--all` is given.

The join is mechanical: the statement hash is the checker's, and the proof state is
a comment-stripped scan of the declaration's own text. No annotation is involved.

```console
$ python3 spec/kb/status.py build [--force] [--all]
$ python3 spec/kb/status.py show <pin declaration>
$ python3 spec/kb/status.py stats
$ python3 spec/kb/status.py selftest
```

## Generated data lives in `tmp/kb/`

The corpus, the two indexes, the seed candidates and the pin-status join go to
`<workspace>/tmp/kb/`, next to the pin corpus (`tmp/flt-statements`) and the
checker's state (`tmp/check-port`); a consumer that caches its own readings will
use the same directory. `tmp/` is gitignored, so nothing there can be committed by
accident, and it survives across runs. `KB_CACHE` overrides the location (a scratch
run, or a cache outside the checkout); `build` prints the one in use. Everything
there is disposable and rebuilds in seconds.

## Usage

Run from `lean/` (or pass absolute paths):

```console
$ python3 spec/kb/kb.py build [--force]        # the corpus and the two indexes
$ python3 spec/kb/kb.py seed [--limit 20]      # docstring candidates, by impact
$ python3 spec/kb/kb.py imports Definitions/Def_ModularCurve_X0ModL.lean …
$ python3 spec/kb/kb.py selftest
```

`build` is incremental: it rescans only when the set of files, the newest mtime or
the parser digest changed; `--force` rescans anyway.

## What this does not do

- **No annotation.** The notation policy, the glosses and the roles are
  hand-written decisions about presentation. They are not derived from the port
  and they are not here; a consumer keeps them and applies them.
- **No prose, no network.** Nothing in this directory calls a model or opens a
  socket. A reading is data, and presenting it is a separate program.
- **No Lean, no oleans.** The corpus is text-level: it sees the written statement,
  not the elaborated type. Section `variable`s that a statement uses are not
  synthesized as binders (they appear as free names), and coercions the
  pretty-printer would insert are absent. An olean source is a later decision, not
  a bug fix.
- **No proof bodies from the pin.** The pin corpus stores statements, so a pin
  declaration shows its signature. A port body is read from the source.
- **No statement checking.** That is `spec/check_port.py`; this tool never invokes
  it and cannot tell whether a port statement is faithful.
- **No proof checking.** `status.py`'s `body` is a comment-stripped scan for
  `sorry`/`admit` in the declaration's own text, not a build. A row can read
  `proved` and still fail to compile; a module with no importer is marked
  `orphan`, which is a wiring fact, not a proof fact.

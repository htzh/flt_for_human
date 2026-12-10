# Study 004 — fln-parse on the ported modules

Date: 2026-12-09 · Parser: `fln-parse` at `franken_lean` `4efb75bb4`
· Corpus: `lean/FLTForHuman` (1,630 modules, Lean `v4.34.0` + mathlib `v4.34.0`)
· Follows [003 — tree-sitter on FLTForHuman](003-fltforhuman-parser-report.md)

Study 003 settled on the permissive `Julian/tree-sitter-lean` grammar plus chunked
resync: it recovers 98.8% of declarations, but 7.0% of statements still carry a parse
error, 1.25% lose text, and its §8 has to hand-patch the token set (`⁄`, `⧸`, `⟮…⟯`,
`∞`, …) one bump at a time. That is an extraction tool, not a parser that can say whether
a module is valid Lean. Since then
[`franken_lean`](https://github.com/Dicklesworthstone/franken_lean) has grown a full Lean 4
parser (`crates/fln-parse`), pinned to Lean `v4.32.0`. This study measures that parser on
the port.

## Verdict

**fln-parse handles the shape of every ported module and every core Lean 4 construct I
probed, and refuses most declarations for one reason only: it has no mathlib environment.**
Its grammar census is `Init` + `Std` of the pinned Lean `v4.32.0`
(`contracts/REFERENCE_GRAMMAR_CENSUS.txt`: 1,077 `Init`+`Std` modules, 957 syntax
registrations); the port imports mathlib
`v4.34.0`. Not one of the 1,630 modules names only census modules, so every file was parsed
with the fallback grammar.

What that costs, measured on all 1,630 modules:

| | |
|---|---|
| module headers parsed | **1,630 / 1,630** (100%) |
| bodies split into top-level commands | **1,608 / 1,630** (98.7%) |
| top-level commands | 89,514 |
| commands parsed clean | **56,954 (63.6%)** |
| declaration commands | 41,560 |
| declarations parsed whole | **16,678 (40.1%)** |
| declaration *statements* parseable (proof replaced by `by sorry`) | **22,901 (55.1%)** |
| files with no failing command | 32 (2.0%) |
| files where every declaration statement parses | 128 (8.0%) |
| throughput | ≈ 40 ms/file (command mode), ≈ 11 ms/file (whole-module mode) |

The failures are not parser bugs. They are unresolved *imported parser extensions*:

- 15,357 declaration failures are a **lexical refusal** — the token table has no entry for
  the character, so a mathlib notation such as `ˣ`, `∑`, `‖`, `≃`, `⧸`, `''`, `∫` cannot
  even be lexed. Top offenders: `ˣ` 3,383 declarations, `∑` 1,594, `‖` 1,428, `≃` 1,063,
  `⊤` 800, `⁄` 688, `⧸` 420, `''` 345.
- 3,215 declaration failures are an **unknown tactic** (`nlinarith`, `positivity`, …).
- 6,223 declarations fail **only in the proof**; their statement parses once the proof is
  removed.
- `lemma` (2,749 line-initial declarations in 181 modules) and `Type*` / `Sort*` (7,449
  uses in 1,052 modules) look like core syntax but are not: both are registered by the
  port's own dependencies, and Lean `v4.34.0` with only `Init` imported rejects them too
  (§5).

Handing the parser the missing notation at source level — 830 mathlib `notation` /
`infix` / `syntax` declarations, parsed and installed by fln-parse itself — moves statement
coverage from 55.1% to 75.8%; also neutralising `Type*` (the one `elab`-registered term
extension in that set) reaches **81.1%** (§6). That is the ceiling of the source-level
route; the rest needs the parser journal from the imported `.olean` files. The journal
reader itself reads those artifacts (the format is compatible); it is the pinned admission
gate and the macro side that stop it today (§8).

## 1. What fln-parse is, and what it was given

`fln-parse` is an exact, table-driven Lean 4 parser, not a permissive grammar:

- `BuiltinInterpreter::parse_module(source, steps)` parses a whole file — header, then one
  command at a time, with token-level recovery — against the pin-extracted builtin parser
  table (`contracts/REFERENCE_GRAMMAR_CENSUS.txt`, 3,868 registrations, 238 builtin
  tokens, 810 node kinds, generated from Lean `v4.32.0`).
- `FileGrammar` adds a file's *imports'* syntax on top: `FileGrammar::new(prelude, imports,
  module)` walks the census closure of the header's import list. A module the census does
  not describe is **refused, never skipped** (`UnknownModule`), because a table missing an
  import's tokens would silently relex the file.
- `command_scope::partition` splits a body into top-level commands using that grammar;
  `parse_source_command` parses one command losslessly; `FileGrammar::declare` installs the
  `syntax` / `notation` / `macro` declarations the file itself makes.

The port's headers name `Mathlib.*`, `Batteries`, `FLTForHuman.*` — none of which the census
describes. `FileGrammar::new` therefore failed for **1,608 of 1,608** parsed files and the
driver fell back to `FileGrammar::new(prelude, &[], module)`, i.e. the implicit `Init`
closure only. That fallback is the honest stand-in for "fln-parse as shipped", and it is
what the headline table measures.

## 2. Method

A scratch Rust driver (untracked; it calls only the public API above) ran two modes over
`lean/FLTForHuman`:

- **module mode** — `parse_module` on every file, recording the header, command count,
  every `InterpError` with its byte offset, and whether the step budget was exhausted. This
  is the natural whole-file entry point.
- **command mode** — `parse_source_header` + `FileGrammar` + `command_scope::partition`,
  then `parse_source_command` once per command, applying scope commands
  (`namespace`/`section`/`open … in`) and `declare`-ing each file's own syntax as it goes.
  Failures carry a class (`lexical`, `generated`, `outside-seed`) and the source text at the
  failure offset.

Declarations get one extra probe: when a declaration command fails, the text before its
first top-level `:=` is re-parsed with `:= by sorry` appended. That separates "the statement
needs notation fln-parse lacks" from "only the proof does". It is the same statement/proof
split study 003 used.

Two caveats. The declaration denominator (41,560) comes from the same partitioner, so a
command whose start token is not in the pinned table can be merged into its predecessor;
`lemma` in particular is not a command-start token for Lean `v4.32.0` (§5), which undercounts
declarations. And "statement parseable" means *this* grammar accepted the statement, not
that it is the right statement.

## 3. Whole-module mode

| metric | value |
|---|---|
| files | 1,630 |
| headers parsed | 1,630 |
| files with zero parse errors | 5 |
| errors, total | 49,426 |
| errors per file, mean | 30.3 |
| errors per file, median first-error position | 17% of the file |
| step-budget exhaustions | 0 |
| wall clock | 18.6 s (11.4 ms/file) |

Only five modules survive a whole-module parse — the ones that use nothing but `Init`
notation (`ModularForms/JInvariant.lean`, `Elliptic/TateModuleRankD.lean`, …). Everything
else fails at the first mathlib token. Because the recovery loop consumes one token per
stall, error counts per file (mean 30) are cascade counts and should not be read as damage
estimates; command mode (§4) is the reliable view.

## 4. Command mode

**1,608 files partitioned; 22 were refused outright.** All 22 go through the same defect:
`lemma` is not a command-start token in the pinned `v4.32.0` table, so the partitioner only
starts a new chunk at a token it knows. A `lemma` that follows a *declaration* is merged
into that declaration's chunk (which then reports `unexpected trailing input` at the
lemma); a `lemma` that follows a *non-declaration* command — `variable`, `end`, `open`,
`section`, `attribute`, `omit … in`, `set_option … in` — is merged into that command's
chunk, which has no grammar at all, and the whole file is refused. The minimal repro is

```lean
import Mathlib
variable (n : Nat)
lemma a : True := trivial   -- file refused: `outside-seed` at the lemma
```

Swapping that `variable` for `theorem` makes it parse; swapping `lemma` for `theorem`
everywhere in the corpus removes all 22 refusals (§4.1). Installing `lemma` as a syntax
declaration from mathlib source does *not* help the partitioner: `command_scope::partition`'s
head detection is pinned to the builtin command table, not to the active grammar.

Command classes over the 89,514 partitioned commands:

| class | count | meaning |
|---|---|---|
| parses | 56,954 (63.6%) | exact tree |
| `lexical: token` | 18,144 | a character the token table does not know (mathlib/Batteries notation) |
| `generated` | 11,108 | parser ran and rejected: `unknown tactic` (3,215 in declarations), `unexpected token '('`/`'}'`/`'+'`/`';'` — punctuation of notations fln-parse has no rule for |
| `outside-seed` | 3,107 | a command form outside the bounded grammar — nearly all are `variable`/`omit`/`include`/`open … in` wrapping a `Type*` binder (§5) |
| `lexical: missing end of character literal` | 200 | the `''` image notation |
| `scope-no-tree` | 1 | — |

Of the 41,560 declaration commands: 16,678 parse whole; 22,901 have a parseable statement;
18,659 fail inside the statement itself; 6,223 fail only in the proof.

By subject (declaration statements parseable):

| directory | declarations | statements |
|---|---|---|
| AutomorphicForm | 9,716 | 56.6% |
| ModularCurve | 8,610 | 53.4% |
| AlgebraicCurve | 5,690 | 61.1% |
| ModularForms | 5,334 | 52.3% |
| NumberTheory | 4,050 | 44.2% |
| WeierstrassCurve | 2,420 | 69.8% |
| Topology | 128 | 9.4% |
| MeasureTheory | 155 | 18.7% |

The spread tracks how much mathlib notation a subject's statements carry, not how hard the
statements are: topology and measure theory statements are dense with
`𝓘(ℂ, ℂ)`-style notation and `f '' s` images.

### 4.1 The `lemma` tax, measured

Rewriting every line-initial `lemma` to `theorem` in a copy of the port (2,749 lines in 181
files — a few sit inside comments, where the rewrite is harmless) changes nothing else about
the text, and gives the cleanest reading of the parser without that one defect:

| | as shipped | `lemma` → `theorem` |
|---|---|---|
| files refused by the partitioner | 22 | **0** |
| declaration commands | 41,560 | **42,702** |
| commands parsed whole | 63.6% | 64.0% |
| declarations parsed whole | 40.1% | 41.1% |
| declaration statements parseable | 55.1% | **56.5%** |

So the `lemma` merge costs about 1.4 points of statement coverage and 1,142 declaration
slots. It matters for the headline table in two ways: a declaration followed by a `lemma`
is scored as failing *whole* even though its own text parsed (its statement still passes the
statement probe), and merged lemmas are not counted as declarations at all.

## 5. `lemma` and `Type*` are imports, not core syntax

Both are used pervasively by the port and both fail, which reads like a parser bug. It is
not. Lean `v4.34.0` with only `Init` imported (no mathlib) rejects the same two files:

```
$ lean L.lean          # lemma foo : True := trivial
L.lean:1:0: error: unexpected identifier; expected command
$ lean T.lean          # def bar (α : Type*) : α → α := fun x => x
T.lean:1:18: error: unexpected token ')'; expected term
```

- `lemma` is a **command syntax registration**: `Batteries/Tactic/Lemma.lean:37` declares
  `group("lemma " declId …) : command`, and mathlib re-declares it at higher priority in
  [`Mathlib/Tactic/Lemma.lean:21`](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Tactic/Lemma.lean#L21)
  with a `@[macro «lemma»]` expansion to `theorem`.
- `Type*` is a **term elaborator registration**:
  [`Mathlib/Tactic/TypeStar.lean:63`](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/Tactic/TypeStar.lean#L63)
  — `elab "Type*" : term => …`.

Neither is in the core parser at `v4.32.0` or `v4.34.0`, and neither is a `notation` —
they are parser registrations carried by the imported modules' `.olean` files.
Without loading those artifacts fln-parse cannot know them, and it correctly refuses rather
than guessing.

The same holds for everything else in the taxonomy: `ˣ` is
`postfix:1024 "ˣ" => Units` in `Mathlib/Algebra/Group/Units/Defs.lean:62`, `⁄` is
`notation "Ω[" S "⁄" R "]"` in `Mathlib/RingTheory/Kaehler/Basic.lean:160`, and `nlinarith`
is `syntax (name := nlinarith) "nlinarith" … : tactic` in
`Mathlib/Tactic/Linarith/Frontend.lean:505`.

**What fln-parse does handle.** A 38-snippet probe parsed every core and library command
form except `lemma` (all three spellings tried: bare, `private`, and with a `where`)
and, tested separately, `Type*`/`Sort*`. The forms that do parse: `theorem`, `def`, `abbrev`, `instance`,
`example`, `structure`, `class`, `inductive`, `mutual`, `universe`, `variable`,
`variable … in`, `open`, `open scoped`, `open … in`, `namespace`, `section`, `set_option … in`,
`attribute`, `notation`, `syntax`, `macro`, `elab`, `where` clauses, `termination_by` /
`decreasing_by`, `meta def`, `public theorem`, `@[expose]`, `noncomputable section`,
`local`/`scoped notation`, `#check`, `#eval`, `deriving instance`, `infixl`. Structure
handling is complete: module docs, `import`/`prelude`, namespaces, sections, scoped opens
and attributes all parse in every file of the port.

## 6. Handing it the notation

If the blocker is the import environment, the question becomes: how much of the gap can be
closed without `.olean` loading? The driver has a third mode that walks the mathlib source
tree, extracts `notation` / `notation3` / `infix` / `infixl` / `infixr` / `prefix` /
`postfix` / `syntax` / `macro` declarations as text blocks, and feeds each one to
`parse_source_command` followed by `FileGrammar::declare`, accumulating one grammar. That
grammar then parses the port.

| | candidates | installed | parse failed | `declare` refused |
|---|---|---|---|---|
| mathlib `Mathlib/` tree (8,529 files) | 1,918 | **830** | 349 | 739 |

With those 830 declarations installed, on the same 1,608 files:

| configuration | commands | declarations whole | statements | files, no failing command | files, all statements parse |
|---|---|---|---|---|---|
| as shipped | 63.6% | 40.1% | 55.1% | 32 | 128 |
| + mathlib syntax from source | 74.5% | 60.7% | 75.8% | 80 | 361 |
| + `Type*`/`Sort*` text-rewritten to `Type _`/`Sort _` | 68.0% | 42.4% | 58.4% | 57 | 201 |
| **both** | **79.9%** | **64.8%** | **81.1%** | **177** | **607** |

`lemma` parses in the bootstrapped grammar (mathlib's own registration installed), which
confirms §5's diagnosis from the other side. `Type*` does not: it is registered by `elab`,
not by `notation`/`syntax`, so the source-level route cannot install it — the rewrite row is
a stand-in for what an `.olean` parser journal would supply.

The residual 18.9% of statements under both fixes is the part of mathlib's (and Batteries')
syntax that my extractor did not install: the 739 `declare` refusals (macro-backed and
unsupported descriptions), the 349 blocks that did not parse as commands, notations from
packages outside `Mathlib/`, and the scope-sensitive `scoped` registrations I flattened.

## 7. Comparison with study 003 (tree-sitter)

Do not read 55% against study 003's 7.0% statements-with-error as "fln-parse is worse".
The two tools answer different questions, and study 003 measured a smaller port (709
modules, 2026-10-18) than the 1,630 here:

- tree-sitter's grammar is **permissive**: its grammar grew a wide operator set (study 003
  §3 added norm notation, `⟪ ⟫`, restriction operators), unknown tokens still lex, and a
  failed region still yields a `declaration` node with a byte span. On the 709-module port
  it retained 98.8% of declarations (with resync) while 7.0% of statements contained a parse
  error and 1.3% lost text. It measures "can we find and slice the declaration".
- fln-parse is **exact**: an undeclared token is a lexical refusal, not a node. It measures
  "is this exactly valid Lean 4 with this environment". With the environment it has
  (Init+Std of `v4.32.0`), 63.6% of the port's commands are exactly valid.

The useful reading is the gap between the two numbers. Every one of fln-parse's refusals is
a place where the port leans on an import; tree-sitter absorbs those places silently, and
study 003's §5 token table (norm, `⁄`, `⧸`, `∞`, `→₀`) is the subset of them that broke
tree-sitter too. The set fln-parse refuses is a *superset*: it includes everything
tree-sitter parsed by guessing.

Practical consequence for the index: tree-sitter + resync is still the only tool that
produces a declaration inventory for the port today. fln-parse cannot replace it until it
can read the port's import syntax.

Follow-up: [005 — a syntax spine for the reader](005-syntax-spine-for-the-reader.md) uses the
tree-sitter measurements above to design the reader's syntax layer (declarations, scope chain,
`variable` binders) as an offline JSON spine, keeping fln-parse out of the display path.

## 8. What it would take

Three layers separate fln-parse from the port's syntax. Only the first is a policy gate; the
format is not the obstacle.

**1. The pin guard.** `fln check-olean` and `fln olean inspect` refuse a mathlib artifact on
its header:

```
decode: incompatible .olean header: header field `lean_version` is "4.34.0",
but the pinned Reference (v4.32.0, 8c9756b2...) writes "4.32.0"
```

No flag relaxes this. `--policy compat-bench` is a *checker* policy and still refuses;
`fln_olean::pin::check_pinned_header` holds `flags`, `lean_version`, `githash` and the padding
bytes, and every door that claims a pinned artifact calls it
(`fln-admission::require_pinned_header`, on the exported part and each companion). It is
deliberately at least as strict as Lean's own loader, which refuses on `githash` when
`LEAN_CHECK_OLEAN_VERSION` is set.

**But the format decoder handles these files.** `OleanView::parse` is documented as a format
decoder that does not apply the pin, and calling the journal reader directly
(`OleanView::parse` → `extension_payloads` → `fln_olean::source_extensions::parsers::decode`)
reads the real mathlib `v4.34.0` artifacts:

| artifact | parser journal rows decoded |
|---|---|
| `Mathlib/Tactic/TypeStar.olean` | 6 |
| `Mathlib/Tactic/Linarith/Frontend.olean` | 663 |
| `Mathlib/Tactic/Lemma.olean` (cumulative) | 4,332 |

So "fln cannot read v4.34 oleans" is wrong as stated: it cannot *admit* them at the v4.32
pin, and no door exposes the ungated reader.

**2. Descriptions and macros are coupled to admission.** A journal row is structural identity
— category, declaration, priority. Turning it into a parser rule needs the `ParserDescr`
reconstructed from the payload *against an admitted environment*
(`crates/fln/src/imported_parsers/descriptions.rs` resolves parser references through it), and
`fln check-source --imported-syntax MODULE` only accepts modules fln checked. Separately, the
CLI gates `--imported-syntax` on `--imported-macros`, whose census must match the pinned
builtin partition and whose macro bodies come from `.ir` companions beside the `.olean` —
mathlib artifacts ship no `.ir`, so macro- and `elab`-backed registrations cannot come from a
mathlib olean at all. The parser-side data (`FileGrammar::import_artifact`, parser-only rows)
does not need macros; the current command surface does.

**3. Then the version pin itself.** The port is Lean/mathlib `v4.34.0`; the reference and
corpus pins are `v4.32.0` (`SUITE.lock`). Admission of the port's closure, and any census
generated against its sources, both need the pin to move.

Routes, in increasing distance from what exists:

1. **A `v4.34.0` pin ceremony.** Necessary for any of the below; it makes admission possible
   and the decoder's structural read authoritative rather than a probe.
2. **A mathlib/Batteries grammar census** from the port's sources (the format and generator
   already exist: `scripts/extract/gen_grammar_census.sh` → `contracts/REFERENCE_GRAMMAR_CENSUS.txt`).
   This is what `FileGrammar::new` consults when a header imports `Mathlib.*`; §6 is a crude
   prototype of it (81.1% of statements) and it is the cheapest route because it needs no
   olean loading.
3. **Admit the closure and install the journals** (`--imported-syntax` per module, or the
   library-level `import_artifact` path with descriptions reconstructed as `fln` already does
   for checked modules). This is the only route that recovers `elab`-registered parsers
   (`Type*`), macro-backed commands and tactic syntax exactly. The reader works; what is
   missing is un-gated admission and a macro story for third-party artifacts.

Answering "would a `v4.32.0` mathlib be enough": it would remove the version mismatch and let
the journals be admitted, and it would therefore recover the notation and tactic parsers —
which is the 75.8%-and-up range §6 measures. It would not be "no problem": the port's sources
are `v4.34.0` and could use syntactically new forms the older journal lacks, and macro/`elab`
extensions from mathlib still could not be *executed* from its artifacts.

For the FLT-for-human index, the recommendation is unchanged from study 003: keep
tree-sitter for extraction, and treat fln-parse as the exactness oracle it is — useful today
on core-syntax fragments and on checking that a statement, once its imports are supplied, is
really valid Lean rather than a tree-sitter guess.

## Reproducing

The driver is a scratch Rust crate that depends on `fln-parse`, `fln-syntax` and `fln-core`
by path (no third-party dependencies, so it builds offline with the pinned nightly) and uses
only the public API named in §1. Per-file TSV records — one line per file, per error, per
failing command — are what every number above was computed from; the runs are
deterministic.

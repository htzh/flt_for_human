# Direct-IWYU imports, minimal visibility

**Status: adopted as porting practice.** This note records why modules in the port list their
direct dependencies instead of relying on transitive re-exports, and why `lake shake` is not part
of the workflow.

## 1. The rule

Every module directly imports every module whose definitions, theorems, instances, or
elaboration-time resources it uses.

- **Project modules (`FLTForHuman.*`, `Reserve.*`) are always direct.** Never depend on an
  intermediate project module to re-export another project module. If a file uses a symbol
  defined in `FLTForHuman/Foo.lean`, it lists `FLTForHuman.Foo` itself, even when another
  imported project module already reaches it.
- **Mathlib and other external libraries may use their own transitive imports.** For external
  libraries, reduce the direct requirements against the external public-import DAG to a small
  frontier of headers, so that one Mathlib header covers hundreds of leaf modules rather than
  producing hundreds of separate imports.
- **`public import` is for the public signature, `import` is for the proof body.** A module
  belongs in the public import block only if a public declaration's type or exported data uses it.
  Everything needed only by proofs, private helpers, tactics, or elaboration goes in the private
  import block.

This is the Include What You Use discipline. The import block is a statement about the module's
own dependency surface, not a description of what happened to be reachable through an earlier
module in the tree.

## 2. Why direct imports

### 2.1 Top-down hardening

The public import graph of the port is part of its API. If a file reaches `ProjectA` only through
`ProjectB`, then changing `ProjectB`'s imports, visibility, or public/private split can break the
file even though `ProjectB`'s own statements did not change. Listing `ProjectA` directly makes the
file independent of `ProjectB`'s re-export choices.

This matters most when working top-down. A file near the top of the tree should not acquire new
coupling because a lower file happened to re-export something. When the lower file is later
hardened, the top file should not need to be touched.

### 2.2 Exact public/private split

The `.olean` and `.olean.private` files already separate public signatures from proof bodies. An
import analyzer can therefore compute the two dependency sets exactly:

- public requirements come from the public `.olean` constants and from exported extra module uses;
- private requirements come from `.olean.private` constants and non-exported extra module uses,
  after subtracting the public requirements.

The resulting header tells the reader, and the build system, which imports are part of the API and
which are implementation details.

### 2.3 Smaller public closure and smaller cascades

Because public imports are minimal, the subset of the tree that a public API change can force to
rebuild is smaller. Proof-only dependencies stay private and do not become downstream API. A
consumer that needs a private dependency must import it explicitly, where the dependency is
visible and local.

## 3. Why not `lake shake`

`lake shake` minimizes the number of import lines by treating one import as a replacement for
another when the second is reachable through the first. That is useful for an isolated frozen
library, but it is the wrong objective for a project being hardened from the top down:

- it can delete a direct project import in favour of a transitive project re-export, recreating
  exactly the coupling that direct-IWYU removes;
- a later public/private split or import cleanup in the intermediate module then breaks the
  consumer, even though the consumer's own code did not change;
- its result depends on the current import graph, so it is not stable under upstream refactoring.

No `lake shake` is run on port modules. The direct-IWYU analyzer is the tool for import cleanup.
The cost is a few more explicit lines in headers; the benefit is a stable, locally readable public
import graph.

## 4. Visibility: strip `@[expose]`, minimize `public section`

### 4.1 `section`, not `public section`

Use a plain `section` (or top-level declarations) as the default. Mark only the exported API
declarations `public` individually. A `public section` makes every declaration public by default,
which hides the actual API surface and invites accidental re-exports.

In the experimental Deligne–Serre refactor the four touched modules use plain `section` with
explicit `public` markers on the headlines and the intentionally shared declarations. There is no
`public section` in those files.

### 4.2 Strip `@[expose]`

Remove `@[expose]` by default. A public definition whose body must be unfolded in a downstream
proof can be exposed locally when a proof actually requires definitional reduction; do not expose
a whole section or a definition merely because an earlier file exposed it. The public signature
and the proof-body dependency are recorded separately by the `.olean` and `.olean.private` split.

When converting an `@[expose] public section` module:

1. replace the header with a plain `section`;
2. mark the exported declarations `public`;
3. build the defining module, then every direct consumer;
4. if a consumer needs a definition to unfold, expose that specific definition (or rework the
   proof), rather than restoring the whole section.

## 5. Workflow

### 5.1 Build the target first

The analyzer reads compiled artifacts, so the target module must be freshly built with both its
public and private parts present:

```bash
cd lean
LEAN_NUM_THREADS=5 timeout 110 lake build <Module>
```

### 5.2 Analyze `.olean` and `.olean.private`

Load the module data parts with `readModuleDataParts` in the order public `.olean`, optional
`.olean.server`, and `.olean.private`. The `.olean.server` part is needed only as a compacted
dependency region so that the `.olean.private` part decodes; it is not a source of requirements.
Load an environment with the target module at private level (`importModules`,
`OLeanLevel.private`) so that module indices and extra module uses are available.

Collect constants and extra uses strictly from the public `.olean` and `.olean.private` parts.
Do not walk `.olean.server` constants or server-only extension entries: docstrings, linter
metadata, and links such as `[MyThm]` live there and can mention imports that are not used by the
module's code or public API. Allowing those server-only references through would promote an
unused or private dependency into the generated header.

Collect separately:

- for public: iterate the public `.olean` constants, walk their types and any public values with
  `Expr.getUsedConstants`, resolve each constant with `env.getModuleIdxFor?`, and add every
  exported `ExtraModUse`;
- for private: do the same over `.olean.private` constants and non-exported `ExtraModUse`s.

Remove the target module itself, subtract the public modules from the private set, and restrict
candidates to the target's current transitive import reachability. That reachability restriction
prevents a duplicate module copy (`Reserve.*` versus `FLTForHuman.*`) from being introduced.

### 5.3 Split and reduce

For every remaining module:

- if it is a project module, emit it directly: `public import` for the public set, `import` for
  the private set; do not transitively reduce across project modules;
- if it is external, reduce it against the external public-import DAG to a frontier of headers,
  then emit the frontier with the same public/private split.

Do not reduce an external module through a project module, and do not reduce a project module
through another project module. The public closure of a project module is not a substitute for a
direct project import.

### 5.4 Write the header

Put the public imports first, then the private imports, each sorted. Keep the module header
comment, then `module`, then the imports, then `section`. The analyzer output is the proposed
header; inspect it before editing.

### 5.5 Verify

Build the module. Then build its direct consumers. The public declarations and signatures must not
change; only the import block should. Run the normal checker and a `#check` of the public
headlines if the module has a pinned or shared API.

## 6. Escape hatches

Constant inspection sees elaborated expressions and `ExtraModUse`s, not every syntactic dependency.

- **Notation, `open`, or attributes with no constant in an expression.** If removing an import
  causes a missing notation, open, or attribute error, restore that import and tag it
  `-- iwyu: keep` with the reason.
- **Duplicate module copies.** If a constant is available from both a `Reserve.*` module and an
  unimported `FLTForHuman.*` module, prefer the module already reachable from the target's
  current closure; do not pull in a new duplicate.
- **Implicit `Init`.** The module system supplies the implicit default imports; do not add `Init`
  explicitly.
- **Elaboration-only dependencies.** `ExtraModUse` entries are part of the requirement set; keep
  tactic and instance modules even when no constant in the proof term names them.

## 7. Example

The Deligne–Serre refactor is the first worked example; its record is
[TOPIC-frobenius-conjugacy-and-trace-assembly.md](deligneSerre/TOPIC-frobenius-conjugacy-and-trace-assembly.md).
The four edited modules have direct project imports split by public/private use and a small
external Mathlib frontier. `FrobeniusAtPlace.lean`, for instance, publicly imports
`GaloisRep.Defs.FrobeniusTrace` and `GaloisRep.Defs.Ramification`, privately imports
`NumberTheory.ValuationAtPlace`, and keeps only the Mathlib frontier needed for public and proof
dependencies.

The practical test for future edits is simple: if an upstream project module changes its imports
or its public/private split, the direct-IWYU consumer must still build without touching the
consumer.

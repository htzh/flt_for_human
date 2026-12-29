# FLT for human

We will be developing math notes and tools to comprehend the Lean proof of FLT.

## Local search

Use `rg`! Repos are large. `grep` and `find` will time out!

## Porting

We are porting parts of FLT using the [playbook](lean/porting-playbook.md).
Use tree `lake build` intelligently, i.e. not after every edit.
All tool calls must finish within 2 minutes or time out.
You are not allowed to use a loop to circumvent the 2 minutes limit.
Exception will be explicitly granted by the user.
Exempted lake builds on specific targets must use LEAN_NUM_THREADS=5 to limit memory thrashing.

## Subagents

Subagents should use reasonable effort to do the task assigned. Do NOT further spawn workers.
Message the manager early with blocking issues.
Return with status if assigned tasks cannot be finished with reasonable effort.

## Dependendcy tools

You must be familiar with the dependency tools and use them for research before you make any claims about what are and
are not needed for the project.
`tools/deps/` is untracked and contains tools for studying the dependency graphs.

## git

This project is separately tracked on its own with a public repository.
Only user should commit and push to origin.

Git tracked files will be published on the internet.
Don't cross ref an untracked local file.
If needed directly quote content or cross ref a public repo.
 
tools/ for now are not git tracked and won't be published

### tmp space

* `/tmp` is `tmpfs`: it does not persist across tool calls.
* `tmp/` in the project dir are not git tracked.

## Web access

The MCP web tools are metered and expensive. Do not reach for them by default.

* **Never use the `web_fetch` MCP tool.** For any known URL use direct egress — `curl -sSL` (or `wget`) — and write to `tmp/` or pipe straight into `grep`/`sed`, remembering `/tmp` does not persist. Direct https works from this sandbox for github, raw.githubusercontent.com, the tianyipeng static site, docs sites, and API endpoints.
* Use `gh` (already authenticated as `htzh`) for GitHub: `gh api`, `gh search code`, `gh search issues` — 5000 req/h, and no MCP cost.
* **`web_search` only if strictly necessary** — i.e. the URL/entity is genuinely unknown and neither the local FLT/mathlib clone, `gh`, nor a direct API (Wikipedia, arXiv, Crossref, npm) can answer it.
* One `web_search` call fans out to **one metered LLM+search request per query**, so batch queries into a single call and never repeat a rephrased query. Verify each result; a search that errors out has still been paid for.
* Prefer following a hit with `curl` rather than a second MCP call.

## FLT urls

Anthropic's FLT is both available on github and cloned locally.
Work with the local copy but reference the public copy in public (git tracked) files.
Because Github limit 1000 files per directory not all files in the local clone are rendered by Github.

* For Lean files we should use the raw addresses: e.g. `Definitions/Def_FLTPrelim_FreyPackage.lean` -> `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/refs/heads/main/Definitions/Def_FLTPrelim_FreyPackage.lean`
* When citing line numbers, pin the source to a git version — `/main` is not stable. Use the commit sha (full or short) instead of `refs/heads/main`, e.g. `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Definitions/Def_FLTPrelim_FreyPackage.lean` and `https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/html/route/s1.html`. The current pin is `aa2d8b3` (see the workflow note for how to re-pin).
* Most of html files can be reached as normal, with the top url `https://github.com/anthropics/fermats-last-theorem/blob/main/html/index.html`. 
However there are 1450 definition modules, htmls in the `def/` can only be reached through the raw urls.
Github serves all htmls as texts.
The main author is hosting a static website so for user convenience we could point there: `https://tianyipeng.github.io/fermats-last-theorem/def/ModularCurve_XHDRModelAtP.html`.

### Line anchors

Github renders `/blob/` pages and supports line fragments: `#L66` highlights line 66 and `#L66-L69` highlights that range. Prefer them over a line number in the link label, so that mathlib and FLT citations are clickable:

* Rendered: `https://github.com/leanprover-community/mathlib4/blob/v4.33.0/Mathlib/FieldTheory/Galois/Basic.lean#L54-L59`
* Rendered: `https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_FLTPrelim_GaloisRep.lean#L74-L77`
* Not rendered: `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Definitions/Def_FLTPrelim_GaloisRep.lean` — `#L66` would do nothing here.

`raw.githubusercontent.com` stays correct when the content must be quoted verbatim or fetched by a tool; it just cannot carry an anchor. Only a *directory listing* is truncated at 1000 files, so a file page under `Definitions/` is fine even though the directory cannot be browsed.

## Github issues

**Scope.** These delimiters are for Markdown that GitHub renders — the tracked note files, issues and pull requests. They are not what the DSH GUI renders: chat replies and the document preview use KaTeX with standard LaTeX, so write inline math as `$...$` (or `\(...\)`) and display math as `$$...$$` (or `\[...\]`), with single backslashes throughout (KaTeX lands when the message settles, not mid-stream). The backtick form and the `\\` display escaping below show up as raw text in the GUI.

Inline math must use the backtick form: open with a `$` immediately followed by a backtick, close with a backtick immediately followed by `$`. Inside this form backslashes are literal — no double backslash is needed, so `\#` and `\,` are enough. That literalism is Markdown-only: GitHub still HTML-escapes `<`, `>` and `&` here, so write `\lt`, `\gt` and avoid a bare `&` ([notes/github-markdown-math.md](notes/github-markdown-math.md)).

Display math `$$...$$` is the one place where `\\` is still needed to produce a single `\` (e.g. `$$\mathrm{card}\\,E[n]$$`). In particular a matrix row separator is typed `\\\\`, and the punctuation macros `\{`, `\}`, `\;`, `\,` are typed `\\{`, `\\}`, `\\;`, `\\,`; a single backslash before a letter (`\Delta`, `\mathrm`, …) is left alone. A `pmatrix` written with `\\` collapses to one row.

Never use bare `$...$` inline math: its escaping rules differ from the backtick form and are easy to get wrong. `tools/check_math_delimiters.py` flags any bare `$`.

Use `\mathrm{...}` rather than `\operatorname{...}` in equations (e.g. `\mathrm{card}\,M`, `\mathrm{GL}_2`).

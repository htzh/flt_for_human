#!/usr/bin/env python3
"""kb.py — the mechanical data behind reading one ported declaration.

What this is
------------
The port changes every day, so there is no exported database here.  This is a
*producer*: it parses the port once, caches the result under the workspace's
gitignored `tmp/kb/` (override with `KB_CACHE`), and writes the data a consumer
needs to read a statement.

    statements.tsv    one row per declaration: file, line, kind, name, statement
                      hash, and the statement as written
    specpins.tsv      port module -> the pin source its `spec-pin:` header names
    references.tsv    project declaration -> how many statements mention it
    seed-glosses.tsv  every `/--` docstring sentence, with its declaration

All four are functions of the ported Lean alone: build twice on the same tree and
the bytes are the same.  There are no hand-written tables here and no network
access, and nothing outside this repository is read.

The parser is `spec/lean_parser.py`, through `spec/statement_db.py`; sharing it is
what makes the corpus agree with the statement checker.

What a consumer imports
-----------------------
Besides the files above, this module is the library for the mechanical half of a
reading: `Corpus` (name lookup and body extraction), `skeleton` (binders and the
top-level conjuncts of a conclusion), `idents`, `ns_of`, `resolve_in`,
`load_references` (impact order), `pin_row` (a statement the port has not written)
and `seed_rows` (docstring candidates).  A consumer applies its own notation,
glosses and roles on top; none of that belongs here.

Usage
-----
    python3 spec/kb/kb.py build [--force]        # the corpus and the two indexes
    python3 spec/kb/kb.py seed [--limit N]       # docstring candidates, by impact
    python3 spec/kb/kb.py imports <pin module> …
    python3 spec/kb/kb.py selftest

`build` is cheap when nothing moved: it rescans only when the file count, the
newest mtime or the parser digest changed, and `--force` rescans anyway.  `build`
prints the cache in use, and everything in it is disposable.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
import tempfile
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

HERE = Path(__file__).resolve().parent
SPEC = HERE.parent
ROOT = SPEC.parent
sys.path.insert(0, str(SPEC))
import statement_db as SDB  # noqa: E402  (the parser is the contract)

WORKSPACE = ROOT.parent


def _cache_root() -> tuple[Path, str]:
    """Generated artifacts go to the workspace's ignored `tmp/kb/`.

    The repository keeps its generated data in `tmp/` — the pin statement corpus is
    `tmp/flt-statements`, the checker's state is `tmp/check-port` — and `tmp/` is
    gitignored, so nothing here can be committed by accident.  `KB_CACHE` overrides
    the location (for a scratch run, or a cache outside the checkout); the path is
    reported by `build` and everything in it is disposable.
    """
    if os.environ.get("KB_CACHE"):
        path = Path(os.environ["KB_CACHE"])
        path.mkdir(parents=True, exist_ok=True)     # an explicit path fails loudly
        return path, "KB_CACHE"
    return WORKSPACE / "tmp" / "kb", "workspace tmp/ (gitignored)"


CACHE, CACHE_NOTE = _cache_root()
SEED = CACHE / "seed-glosses.tsv"  # every docstring candidate, reviewed or not
CORPUS = CACHE / "statements.tsv"
STAMP = CACHE / "statements.json"
SPECPINS = CACHE / "specpins.tsv"
REFERENCES = CACHE / "references.tsv"
FORMAT = 2                       # bump when the built artifacts change shape
PORT_ROOTS = ("FLTForHuman", "Reserve")
SKIP_DIRS = {".lake", "tmp", "spec", "__pycache__"}
DATE = "2026-12-08"

HEADER = re.compile(r"\A\s*/-.*?-/", re.S)
SPEC_PIN = re.compile(r"^[ \t]*spec-pin:[ \t]*(\S+)", re.M)
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_.'₀-₉]*")
HEAD = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|scoped|nonrec|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)"
    r"\s+(\S+)(.*)$", re.S)
SKELETON_KINDS = {"theorem", "lemma", "def", "abbrev", "instance"}


# ----------------------------------------------------------------------- corpus
def port_files(roots: Iterable[str] = PORT_ROOTS, root: Path | None = None) -> list[Path]:
    root = Path(root or ROOT)
    out: list[Path] = []
    for r in roots:
        base = root / r
        if not base.is_dir():
            continue
        for p in base.rglob("*.lean"):
            if SKIP_DIRS & set(p.relative_to(root).parts):
                continue
            out.append(p)
    return sorted(out)


def header_sources(text: str) -> list[str]:
    m = HEADER.match(text)
    return SPEC_PIN.findall(m.group(0)) if m else []


def build_corpus(force: bool = False, root: Path | None = None,
                 quiet: bool = True) -> Path:
    """(Re)build the port statement corpus.  Cached by a cheap stamp, not a clock."""
    root = Path(root or ROOT)
    files = port_files(root=root)
    if not files:
        sys.exit("kb: no Lean files under the port roots")
    newest = max(p.stat().st_mtime_ns for p in files)
    want = {"format": FORMAT, "files": len(files), "newest": newest,
            "parser": SDB.checker_sha1()}
    if not force and CORPUS.exists() and STAMP.exists() and root == ROOT:
        try:
            if json.loads(STAMP.read_text(encoding="utf-8")) == want:
                return CORPUS
        except (OSError, json.JSONDecodeError):
            pass
    CACHE.mkdir(parents=True, exist_ok=True)
    tmp = CORPUS.with_name(CORPUS.name + ".tmp")
    pins_tmp = SPECPINS.with_name(SPECPINS.name + ".tmp")
    refs_tmp = REFERENCES.with_name(REFERENCES.name + ".tmp")
    n = 0
    written: list[tuple[str, str]] = []          # (declaration, signature)
    with tmp.open("w", encoding="utf-8") as fh, \
            pins_tmp.open("w", encoding="utf-8") as pf:
        for p in files:
            rel = p.relative_to(root).as_posix()
            try:
                text = p.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for src in header_sources(text):
                pf.write(f"{rel}\t{src}\n")
            rows, _ = SDB.parse_file(rel, text)
            for (line, end, name, _key, last, kind, priv, _anon, stmt, raw, h) in rows:
                if not name:                      # anonymous instance: no handle
                    continue
                sig = SDB.sig_from_raw(raw)
                fh.write(f"{rel}\t{line}\t{end}\t{kind}\t{'p' if priv else '-'}\t"
                         f"{name}\t{h}\t{sig}\n")
                written.append((name, sig))
                n += 1
    # Which project declarations the statements actually mention.  This is the
    # KB's work list by impact: a name in the statement of 400 declarations is
    # worth explaining before one that appears once.  It is a byproduct of the
    # same parse, not a second scan of the tree.
    index = {name for name, _ in written}
    counts: dict[str, int] = {}
    for name, sig in written:
        ns = ns_of(name)
        seen: set[str] = set()
        for ident in idents(sig):
            if ident == name or ident in seen:
                continue
            seen.add(ident)
            hit = resolve_in(index, ident, ns)
            if hit is not None:
                counts[hit] = counts.get(hit, 0) + 1
    with refs_tmp.open("w", encoding="utf-8") as fh:
        for name, c in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])):
            fh.write(f"{name}\t{c}\n")
    tmp.replace(CORPUS)
    pins_tmp.replace(SPECPINS)
    refs_tmp.replace(REFERENCES)
    if root == ROOT:
        STAMP.write_text(json.dumps(want, indent=1), encoding="utf-8")
    if not quiet:
        print(f"kb: port corpus {n} declarations -> {CORPUS}")
    return CORPUS


@dataclass
class Row:
    rel: str
    line: int
    end: int
    kind: str
    flags: str
    name: str
    nhash: str
    sig: str


class Corpus:
    """The port's declarations, indexed for name lookup and body extraction."""

    def __init__(self, rows: list[Row], root: Path):
        self.root = Path(root)
        self.rows = rows
        self.by_name = {r.name: r for r in rows}
        self.by_last: dict[str, list[Row]] = defaultdict(list)
        self.by_file: dict[str, list[int]] = defaultdict(list)
        for r in rows:
            self.by_last[r.name.rsplit(".", 1)[-1]].append(r)
            self.by_file[r.rel].append(r.line)
        for v in self.by_file.values():
            v.sort()
        self._lines: dict[str, list[str]] = {}

    @classmethod
    def load(cls, path: Path = CORPUS, root: Path | None = None) -> "Corpus":
        root = Path(root or ROOT)
        rows: list[Row] = []
        with open(path, encoding="utf-8", errors="replace") as fh:
            for line in fh:
                f = line.rstrip("\n").split("\t")
                if len(f) < 8:
                    continue
                rows.append(Row(f[0], int(f[1]), int(f[2]), f[3], f[4], f[5], f[6], f[7]))
        return cls(rows, root)

    def lines(self, rel: str) -> list[str]:
        if rel not in self._lines:
            try:
                self._lines[rel] = (self.root / rel).read_text(
                    encoding="utf-8", errors="replace").split("\n")
            except OSError:
                self._lines[rel] = []
        return self._lines[rel]

    def body(self, row: Row, cap: int = 16) -> str:
        """The declaration as written: the signature plus its body, capped.

        The corpus cuts a signature at `:=` (it stores statements, not bodies), so
        the body has to come from the source.  The span runs to the next
        declaration, which is the only end marker the parser guarantees.
        """
        ls = self.lines(row.rel)
        if not ls:
            return row.sig
        later = [x for x in self.by_file.get(row.rel, []) if x > row.line]
        nxt = (min(later) - 1) if later else (row.line + cap)
        return "\n".join(ls[row.line - 1:min(nxt, row.line + cap)]).rstrip()

    def resolve(self, name: str, ns: str = "") -> Row | None:
        """Exact full name, else the name under the enclosing namespace(s).

        Inside a body, Lean writes `periodOf`, not `ModularCurve.periodOf`; the
        declaration's own name carries the namespace, so the prefix search is the
        cheap text-level approximation of elaboration.
        """
        r = self.by_name.get(name)
        if r is not None:
            return r
        parts = ns.split(".") if ns else []
        for k in range(len(parts), -1, -1):
            cand = ".".join(parts[:k] + [name]) if k else name
            r = self.by_name.get(cand)
            if r is not None:
                return r
        return None


def ns_of(name: str) -> str:
    return name.rsplit(".", 1)[0] if "." in name else ""


def resolve_in(index: set[str], name: str, ns: str = "") -> str | None:
    """The canonical name `name` refers to, under the enclosing namespace(s)."""
    if name in index:
        return name
    parts = ns.split(".") if ns else []
    for k in range(len(parts), -1, -1):
        cand = ".".join(parts[:k] + [name]) if k else name
        if cand in index:
            return cand
    return None


def load_references() -> dict[str, int]:
    """name -> how many statements mention it (the impact order)."""
    if not REFERENCES.exists():
        return {}
    out: dict[str, int] = {}
    for line in REFERENCES.read_text(encoding="utf-8").splitlines():
        name, _, count = line.rpartition("\t")
        if name and count.isdigit():
            out[name] = int(count)
    return out


def idents(text: str) -> list[str]:
    out: list[str] = []
    for m in IDENT.finditer(text):
        t = m.group(0)
        if t not in out:
            out.append(t)
    return out


def specpins_map() -> dict[str, list[str]]:
    """pin source path -> port modules whose `spec-pin:` header names it."""
    if not SPECPINS.exists():
        build_corpus(quiet=True)
    out: dict[str, list[str]] = defaultdict(list)
    for line in SPECPINS.read_text(encoding="utf-8").splitlines():
        rel, src = line.split("\t", 1)
        out[src].append(rel)
    return out


# --------------------------------------------------------------------- skeleton
def split_top(s: str, sep: str) -> list[str]:
    """Split at depth-0 occurrences of `sep`, outside (), [], {}."""
    depth = 0
    out: list[str] = []
    start = 0
    i = 0
    while i < len(s):
        ch = s[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and s.startswith(sep, i):
            out.append(s[start:i])
            start = i + len(sep)
            i += len(sep)
            continue
        i += 1
    out.append(s[start:])
    return out


def binder_colon(rest: str) -> int | None:
    depth = 0
    i = 0
    while i < len(rest):
        ch = rest[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and not rest.startswith(":=", i):
            return i
        i += 1
    return None


def parse_binders(block: str) -> list[dict]:
    groups: list[str] = []
    depth = 0
    start = None
    for i, ch in enumerate(block):
        if ch in "([{" and depth == 0:
            start, depth = i, 1
        elif ch in "([{" and depth > 0:
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
            if depth == 0 and start is not None:
                groups.append(block[start:i + 1])
                start = None
    out = []
    for g in groups:
        inner = g[1:-1].strip()
        parts = split_top(inner, ":")
        if len(parts) > 1 and parts[0].strip():
            names = parts[0].strip()
            ty = ":".join(parts[1:]).strip()
        else:
            names, ty = inner, ""
        out.append({"bracket": g[0] + g[-1], "names": names, "type": ty})
    return out


def skeleton(sig: str) -> dict:
    """(name, kind, binders, conclusion, quantifier) from one stored signature."""
    m = HEAD.match(sig)
    if not m:
        return {"name": "", "kind": "", "binders": [], "conclusion": sig, "quantifier": ""}
    kind, name, rest = m.group(1), m.group(2), m.group(3)
    if kind not in SKELETON_KINDS:
        return {"name": name, "kind": kind, "binders": [], "conclusion": rest.strip(),
                "quantifier": ""}
    cut = binder_colon(rest)
    if cut is None:
        return {"name": name, "kind": kind, "binders": [], "conclusion": rest.strip(),
                "quantifier": ""}
    binders = parse_binders(rest[:cut])
    concl = rest[cut + 1:].strip()
    q = concl[:1] if concl[:1] in ("∃", "∀") else ""
    return {"name": name, "kind": kind, "binders": binders, "conclusion": concl,
            "quantifier": q}


# ---------------------------------------------------------------------- pin side
def pin_row(decl: str) -> dict | None:
    """The pin's own row for a declaration (the statement, for a `--pin` read)."""
    try:
        db = SDB.Statements()
    except SystemExit:
        return None
    rows = db.find(decl, limit=1)
    return rows[0] if rows else None


# -------------------------------------------------------------------------- seeds
def seed_rows(corpus: Corpus) -> list[tuple[str, str]]:
    """(declaration, one-sentence `/--` docstring), ordered by reference weight."""
    rows: list[tuple[str, str]] = []
    for row in corpus.rows:
        ls = corpus.lines(row.rel)
        if not ls:
            continue
        j = row.line - 2
        while j >= 0:
            s = ls[j].strip()
            if s == "" or s.startswith("@[") or s.startswith("--"):
                j -= 1
                continue
            if s.endswith("-/"):
                k = j
                while k >= 0 and "/-" not in ls[k] and k > j - 8:
                    k -= 1
                if k >= 0:
                    block = " ".join(ls[k:j + 1])
                    if block.lstrip().startswith("/-!"):    # module docs, not a gloss
                        break
                    text = re.sub(r"/-!?", " ", block).replace("-/", " ")
                    text = re.sub(r"^\s*[-*#>]+", " ", text.strip())
                    text = " ".join(text.split())
                    if text.startswith("#"):
                        break
                    m = re.match(r"(.{20,240}?[.!])(?:\s|$)", text)
                    text = m.group(1) if m else text[:240]
                    if len(text) > 12:
                        rows.append((row.name, text))
            break
    refs = load_references()
    rows.sort(key=lambda rt: (-refs.get(rt[0], 0), rt[0]))
    return rows


# ---------------------------------------------------------------------- commands
def _corpus() -> Corpus:
    if not CORPUS.exists():
        build_corpus(quiet=True)
    return Corpus.load()


def cmd_build(a) -> int:
    path = build_corpus(force=a.force, quiet=False)
    corpus = Corpus.load(path)
    print(f"kb: cache {CACHE}  [{CACHE_NOTE}]")
    print(f"kb: {len(corpus.rows)} declarations, "
          f"{len({r.rel for r in corpus.rows})} modules")
    return 0


def cmd_seed(a) -> int:
    corpus = _corpus()
    rows = seed_rows(corpus)
    CACHE.mkdir(parents=True, exist_ok=True)
    SEED.write_text("".join(f"{n}\t{t}\tport\tseed\t{DATE}\n" for n, t in rows),
                    encoding="utf-8")
    print(f"kb: {len(rows)} declarations carry a /-- docstring "
          f"(ordered by how many statements mention the name)")
    print(f"kb: all candidates written to {SEED}")
    for name, text in rows[:a.limit]:
        print(f"{name}\t{text}\tport\tseed\t{DATE}")
    return 0


def cmd_imports(a) -> int:
    specpins = specpins_map()
    for pin in a.pin:
        p = pin.strip()
        mods = sorted(set(specpins.get(p, [])))
        print(f"# {p}")
        if not mods:
            print("#   no port module names this pin source in a spec-pin header")
            continue
        for m in mods:
            mod = m[:-5].replace("/", ".") if m.endswith(".lean") else m.replace("/", ".")
            print(f"import {mod}")
        print()
    return 0


def cmd_selftest(a) -> int:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "Toy").mkdir()
        (root / "Toy" / "Basic.lean").write_text(
            "/-\nspec-pin: Definitions/Def_Toy.lean\n-/\n"
            "/-- The empty toy. -/\n"
            "def Toy.empty : Nat := 0\n\n"
            "/-- A toy statement. -/\n"
            "theorem Toy.toy (n : Nat) (h : n = 0) :\n"
            "    exists m : Nat, m = Toy.empty := by\n"
            "  exact ⟨0, rfl⟩\n", encoding="utf-8")
        text = (root / "Toy" / "Basic.lean").read_text(encoding="utf-8")
        assert header_sources(text) == ["Definitions/Def_Toy.lean"], header_sources(text)
        rows: list[Row] = []
        for p in port_files(roots=("Toy",), root=root):
            rel = p.relative_to(root).as_posix()
            got, _ = SDB.parse_file(rel, p.read_text(encoding="utf-8"))
            for (line, end, name, _key, last, kind, priv, _anon, stmt, raw, h) in got:
                if name:
                    rows.append(Row(rel, line, end, kind, "p" if priv else "-", name, h,
                                    SDB.sig_from_raw(raw)))
        corpus = Corpus(rows, root)
        assert "Toy.toy" in corpus.by_name, corpus.by_name.keys()
        skel = skeleton(corpus.by_name["Toy.toy"].sig)
        assert [b["names"] for b in skel["binders"]] == ["n", "h"], skel
        assert len(split_top(skel["conclusion"], "∧")) == 1, skel
        seeds = dict(seed_rows(corpus))
        assert seeds.get("Toy.empty") == "The empty toy.", seeds
        # the reference index resolves a body-level name through its namespace
        index = {"Toy.toy", "Toy.empty"}
        assert resolve_in(index, "empty", "Toy") == "Toy.empty"
        assert resolve_in(index, "Nope", "Toy") is None
    print("kb: selftest ok")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("build", help="(re)build the port corpus and its indexes")
    p.add_argument("--force", action="store_true")
    p.set_defaults(fn=cmd_build)

    p = sub.add_parser("seed", help="docstring candidates, ordered by reference weight")
    p.add_argument("--limit", type=int, default=20)
    p.set_defaults(fn=cmd_seed)

    p = sub.add_parser("imports", help="the port import block a pin source needs")
    p.add_argument("pin", nargs="+")
    p.set_defaults(fn=cmd_imports)

    p = sub.add_parser("selftest", help="the parser walk, the skeleton, the seeds")
    p.set_defaults(fn=cmd_selftest)

    a = ap.parse_args(argv)
    return a.fn(a)


if __name__ == "__main__":
    sys.exit(main())

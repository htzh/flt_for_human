#!/usr/bin/env python3
"""status.py — pin declaration -> port match, shelf and proof state.

What this is
------------
`kb.py` answers "what does this one statement say"; this answers "do we already
have this pin declaration, and is it proved?".  It is the generic join between
the two statement corpora:

    pin corpus   tmp/flt-statements/statements.tsv   (`spec/statement_db.py`)
    port corpus  tmp/kb/statements.tsv               (`spec/kb/kb.py`)

and it adds the one fact neither corpus stores: whether the port body still
contains `sorry`.  Both halves are mechanical — the statement hash is the
checker's, and the proof state is a comment-stripped scan of the declaration's own
text — so there is no hand-written table here.

The match tiers, strongest first:

    exact   a port declaration with the same normalised statement (nhash)
    name    the same full name, statement may differ (the port generalised it)
    last    the same last name component only; this is the dependency tools'
            heuristic, reported as a *signal*, not as identity
    none    no candidate

A `last` match is explicitly weaker than the other two: two different theorems
can share a last name.  Every row also says whether the match sits on the
`Reserve/` shelf and whether its body is `proved` or still `sorry`.

Output (tab-separated, first line a header):

    pin_name pin_path pin_line pin_kind pin_flags pin_nhash pin_lines
    match same_stmt port_name port_path port_line port_nhash shelf body importers alts wired

`wired` lists the port modules whose `spec-pin:` header names the pin path.
`alts` counts the other candidates at the same tier.

Usage
-----
    python3 spec/kb/status.py build [--force]
    python3 spec/kb/status.py show <pin declaration>
    python3 spec/kb/status.py stats
    python3 spec/kb/status.py selftest

`build` is incremental: it redoes the join only when the pin corpus, the port
corpus or this format changed.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = HERE.parent
ROOT = SPEC.parent
sys.path.insert(0, str(SPEC))
sys.path.insert(0, str(HERE))
import statement_db as SDB  # noqa: E402
import kb                    # noqa: E402

OUT = kb.CACHE / "pin-status.tsv"
STAMP = kb.CACHE / "pin-status.json"
FORMAT = 3
COLUMNS = ["pin_name", "pin_path", "pin_line", "pin_kind", "pin_flags", "pin_nhash",
           "pin_lines", "match", "same_stmt", "port_name", "port_path", "port_line",
           "port_nhash", "shelf", "body", "importers", "alts", "wired"]
SORRY = re.compile(r"(?<![\w.'])(?:sorry|admit)(?![\w'])")
IMPORT = re.compile(r"^\s*import\s+(\S+)", re.M)


# ------------------------------------------------------------------- proof state
def prove_state(corpus: kb.Corpus, row: kb.Row) -> str:
    """`proved` or `sorry` for one port declaration, from its comment-stripped text.

    The scan starts at the declaration and stops at the next one (or 2,000 lines),
    so a `sorry` anywhere in this declaration is seen and a nested declaration's is
    not.  Block comments are blanked and `--` comments dropped first, so a
    docstring that *mentions* `sorry` does not count.
    """
    text = corpus.body(row, cap=2000)
    text = re.sub(r"--[^\n]*", "", SDB.flat_code(text))
    return "sorry" if SORRY.search(text) else "proved"


def importers_of(corpus: kb.Corpus) -> dict[str, set[str]]:
    """Port module -> the port modules that import it (an empty set is an orphan).

    Only the port roots are scanned; scratch workorders under `lean/tmp/` are not
    live consumers and do not count.
    """
    out: dict[str, set[str]] = defaultdict(set)
    for rel in corpus.by_file:
        for line in corpus.lines(rel):
            m = IMPORT.match(line)
            if m:
                out[m.group(1).replace(".", "/") + ".lean"].add(rel)
    return out


def _best(corpus: kb.Corpus, candidates: list[kb.Row], states: dict[str, str]) -> tuple:
    """The candidate to quote, and how many other distinct candidates there were.

    Preference: a live proved copy, else any live copy, else the Reserve shelf.
    Proof state is scanned lazily and memoised, so a large duplicate cluster is
    not rescanned for every pin row that points at it.
    """
    seen: dict[tuple[str, int], kb.Row] = {(r.rel, r.line): r for r in candidates}
    ordered = sorted(seen.values(),
                     key=lambda r: (r.rel.startswith("Reserve/"), len(r.rel), r.line))
    fallback: kb.Row | None = None
    for r in ordered:
        key = r.rel + ":" + str(r.line)
        if key not in states:
            states[key] = prove_state(corpus, r)
        if not r.rel.startswith("Reserve/") and states[key] == "proved":
            return r, len(ordered) - 1
        if fallback is None:
            fallback = r
    return (fallback or ordered[0]), len(ordered) - 1


# ----------------------------------------------------------------------- classify
def canonical_rows(pin: SDB.Statements, all_paths: bool = False):
    """The pin's citation nodes.

    `P2M/Sol/S_*.lean` proof packages repeat the `Definitions/`/`Theorems/`
    statements under a prefixed name; they are useful for the checker, not as
    nodes, and they are two thirds of the corpus.  `--all` keeps them.
    """
    for r in pin.iter_rows():
        if not all_paths and r.get("path", "").startswith("P2M/"):
            continue
        yield r


def classify(pin_rows, port: kb.Corpus, wired: dict[str, list[str]],
             uses: dict[str, set[str]] | None = None):
    """Yield one record per pin row, joining it against the port corpus."""
    by_hash: dict[str, list[kb.Row]] = defaultdict(list)
    for r in port.rows:
        by_hash[r.nhash].append(r)
    states: dict[str, str] = {}

    for p in pin_rows:
        name = p.get("name", "")
        path = p.get("path", "")
        line = p.get("line", 0)
        candidates: list[kb.Row]
        if p.get("nhash") and by_hash.get(p["nhash"]):
            tier, candidates = "exact", by_hash[p["nhash"]]
        elif name and name in port.by_name:
            tier, candidates = "name", [port.by_name[name]]
        elif name and port.by_last.get(name.rsplit(".", 1)[-1]):
            tier, candidates = "last", port.by_last[name.rsplit(".", 1)[-1]]
        else:
            tier, candidates = "none", []

        rec = {c: "" for c in COLUMNS}
        rec.update(pin_name=name, pin_path=path, pin_line=line,
                   pin_kind=p.get("kind", ""), pin_flags=p.get("flags", ""),
                   pin_nhash=p.get("nhash", ""), match=tier, same_stmt="0",
                   pin_lines=max(0, int(p.get("end_line") or line) - int(line) + 1),
                   alts="0", wired=",".join(wired.get(path, [])))
        if candidates:
            hit, alts = _best(port, candidates, states)
            key = hit.rel + ":" + str(hit.line)
            if key not in states:
                states[key] = prove_state(port, hit)
            rec.update(match=tier, same_stmt="1" if hit.nhash == p.get("nhash") else "0",
                       port_name=hit.name, port_path=hit.rel, port_line=hit.line,
                       port_nhash=hit.nhash, alts=str(alts),
                       shelf="reserve" if hit.rel.startswith("Reserve/") else "live",
                       body=states[key],
                       importers=len((uses or {}).get(hit.rel, ())))
        yield rec


# -------------------------------------------------------------------------- build
def _pin_stamp() -> str:
    p = SDB.CACHE / "statements.json"
    return p.read_text(encoding="utf-8") if p.exists() else ""


def _port_stamp() -> str:
    return kb.STAMP.read_text(encoding="utf-8") if kb.STAMP.exists() else ""


def pin_statements() -> SDB.Statements:
    """The pin corpus, or a clear exit if it has not been built."""
    try:
        return SDB.Statements()
    except SystemExit:
        sys.exit("status: no pin corpus — run `python3 spec/statement_db.py build` first")


def build(force: bool = False, quiet: bool = True, all_paths: bool = False) -> Path:
    pin = pin_statements()
    if not kb.CORPUS.exists():
        kb.build_corpus(quiet=True)
    port = kb.Corpus.load()
    want = {"format": FORMAT, "pin": _pin_stamp(), "port": _port_stamp(),
            "all_paths": all_paths}
    if not force and OUT.exists() and STAMP.exists():
        try:
            if json.loads(STAMP.read_text(encoding="utf-8")) == want:
                return OUT
        except (OSError, json.JSONDecodeError):
            pass

    wired: dict[str, list[str]] = {}
    if kb.SPECPINS.exists():
        for line in kb.SPECPINS.read_text(encoding="utf-8").splitlines():
            rel, src = line.split("\t", 1)
            wired.setdefault(src, []).append(rel)

    OUT.parent.mkdir(parents=True, exist_ok=True)
    uses = importers_of(port)
    tmp = OUT.with_name(OUT.name + ".tmp")
    n = 0
    with tmp.open("w", encoding="utf-8") as fh:
        fh.write("\t".join(COLUMNS) + "\n")
        for rec in classify(canonical_rows(pin, all_paths), port, wired, uses):
            fh.write("\t".join(str(rec[c]) for c in COLUMNS) + "\n")
            n += 1
    tmp.replace(OUT)
    STAMP.write_text(json.dumps(want), encoding="utf-8")
    if not quiet:
        print(f"status: {n} pin declarations -> {OUT}")
    return OUT


# -------------------------------------------------------------------------- read
def load(path: Path = OUT) -> dict[str, list[dict]]:
    """pin name -> its rows (a pin name can occur in more than one pin file)."""
    out: dict[str, list[dict]] = {}
    if not path.exists():
        build(quiet=True)
    with path.open(encoding="utf-8", errors="replace") as fh:
        head = fh.readline().rstrip("\n").split("\t")
        for line in fh:
            f = line.rstrip("\n").split("\t")
            if len(f) < len(head):
                f += [""] * (len(head) - len(f))
            rec = dict(zip(head, f))
            out.setdefault(rec["pin_name"], []).append(rec)
    return out


def best(index: dict[str, list[dict]], name: str) -> dict | None:
    """The row to quote for `name`: exact name, else a dotted suffix, else last name."""
    if name in index:
        return index[name][0]
    suf = [r for rows in index.values() for r in rows
           if r["pin_name"].endswith("." + name)]
    if suf:
        return suf[0]
    last = name.rsplit(".", 1)[-1]
    for rows in index.values():
        for r in rows:
            if r["pin_name"].rsplit(".", 1)[-1] == last:
                return r
    return None


# ---------------------------------------------------------------------- commands
def cmd_build(a) -> int:
    path = build(force=a.force, quiet=False, all_paths=a.all)
    rows = load(path)
    print(f"status: {sum(len(v) for v in rows.values())} rows, {len(rows)} pin names, {path}")
    return 0


def cmd_show(a) -> int:
    index = load()
    rows = index.get(a.name) or ([best(index, a.name)] if best(index, a.name) else [])
    if not rows:
        sys.exit(f"status: `{a.name}` is not in the pin corpus")
    for r in rows:
        print(f"{r['pin_name']}  ({r['pin_kind']})  {r['pin_path']}:{r['pin_line']}")
        if r["match"] == "none":
            print("  no port declaration has the same statement, name or last name")
            if r["wired"]:
                print(f"  pin module is wired to: {r['wired']}")
            continue
        print(f"  match {r['match']}"
              + (" (same statement)" if r["same_stmt"] == "1" else " (statement differs)")
              + (f", {r['alts']} other candidate(s)" if r["alts"] != "0" else ""))
        n = int(r["importers"] or 0)
        uses = f"{n} importer(s)" if n else "ORPHAN (nothing imports it)"
        print(f"  port  {r['port_name']}  {r['port_path']}:{r['port_line']}"
              f"  [{r['shelf']}, {r['body']}, {uses}]")
    return 0


def cmd_stats(a) -> int:
    index = load()
    rows = [r for v in index.values() for r in v]
    by_match = Counter(r["match"] for r in rows)
    by_body = Counter(r["body"] for r in rows if r["body"])
    by_shelf = Counter(r["shelf"] for r in rows if r["shelf"])
    print(f"rows     {len(rows)} pin declarations, {len(index)} names")
    print("match    " + "  ".join(f"{k} {v}" for k, v in by_match.most_common()))
    print("shelf    " + "  ".join(f"{k} {v}" for k, v in by_shelf.most_common()))
    print("body     " + "  ".join(f"{k} {v}" for k, v in by_body.most_common()))
    return 0


def cmd_selftest(a) -> int:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "Toy").mkdir()
        (root / "Toy" / "Basic.lean").write_text(
            "def Toy.proved : Nat := 0\n"
            "theorem Toy.sorryRow (n : Nat) : n = n := by\n"
            "  sorry\n"
            "theorem Toy.general (n : Nat) : n + 0 = n := by\n"
            "  simp\n", encoding="utf-8")
        corpus = kb.Corpus([
            kb.Row("Toy/Basic.lean", 1, 3, "def", "-", "Toy.proved", "h1", "def Toy.proved : Nat"),
            kb.Row("Toy/Basic.lean", 2, 4, "theorem", "-", "Toy.sorryRow", "h2",
                   "theorem Toy.sorryRow (n : Nat) : n = n"),
            kb.Row("Toy/Basic.lean", 4, 6, "theorem", "-", "Toy.general", "h3",
                   "theorem Toy.general (n : Nat) : n + 0 = n"),
        ], root)
        pin_rows = [
            {"name": "Toy.proved", "path": "Defs/Def_Toy.lean", "line": 1, "kind": "def",
             "flags": "-", "nhash": "h1"},
            {"name": "Toy.sorryRow", "path": "Defs/Def_Toy.lean", "line": 2, "kind": "theorem",
             "flags": "-", "nhash": "h2"},
            {"name": "Toy.general", "path": "Defs/Def_Toy.lean", "line": 3, "kind": "theorem",
             "flags": "-", "nhash": "zzz"},
            {"name": "Toy.absent", "path": "Defs/Def_Toy.lean", "line": 4, "kind": "theorem",
             "flags": "-", "nhash": "yyy"},
        ]
        recs = {r["pin_name"]: r for r in classify(pin_rows, corpus, {})}
        assert recs["Toy.proved"]["match"] == "exact", recs["Toy.proved"]
        assert recs["Toy.proved"]["body"] == "proved", recs["Toy.proved"]
        assert recs["Toy.sorryRow"]["body"] == "sorry", recs["Toy.sorryRow"]
        # same name, different statement hash: the port generalised it
        assert recs["Toy.general"]["match"] == "name", recs["Toy.general"]
        assert recs["Toy.general"]["same_stmt"] == "0", recs["Toy.general"]
        assert recs["Toy.absent"]["match"] == "none", recs["Toy.absent"]
        # the Reserve shelf and the last-name fallback
        reserve = kb.Corpus([kb.Row("Reserve/Toy.lean", 1, 2, "theorem", "-",
                                    "Toy.sorryRow", "r1",
                                    "theorem Toy.sorryRow (n : Nat) : n = n")], root)
        rec = next(classify([pin_rows[1]], reserve, {}))
        assert rec["shelf"] == "reserve", rec
        assert rec["importers"] == 0, rec
    print("status: selftest ok")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("build", help="join the pin and port corpora")
    p.add_argument("--force", action="store_true")
    p.add_argument("--all", action="store_true", help="also index the P2M/Sol proof packages")
    p.set_defaults(fn=cmd_build)

    p = sub.add_parser("show", help="one pin declaration's match")
    p.add_argument("name")
    p.set_defaults(fn=cmd_show)

    p = sub.add_parser("stats", help="the join's coverage")
    p.set_defaults(fn=cmd_stats)

    p = sub.add_parser("selftest", help="the tiering and the proof-state scan")
    p.set_defaults(fn=cmd_selftest)

    a = ap.parse_args(argv)
    return a.fn(a)


if __name__ == "__main__":
    sys.exit(main())

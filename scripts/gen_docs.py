#!/usr/bin/env python3
"""Generate the README progress sections, the full index and docs/progress.svg.

Source of truth: docs/index.json (one entry per numbered textbook item, plus
unnumbered supporting results). Lean source links are resolved by scanning the
Lean files, so line numbers never need to be edited by hand.

Usage:
    python3 scripts/gen_docs.py           # regenerate README.md + docs/progress.svg
    python3 scripts/gen_docs.py --check   # exit 1 if anything is stale or invalid (CI)

Requires only the Python standard library (3.9+).
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "docs" / "index.json"
README = ROOT / "README.md"
SVG = ROOT / "docs" / "progress.svg"
FIDELITY = ROOT / "FIDELITY.md"
LEAN_DIR = "AllOfStatistics"

STATUSES = ("proved", "partial", "todo")
EMOJI = {"proved": "✅", "partial": "🚧", "todo": "⬜"}
LABEL = {"proved": "✅ Proved", "partial": "🚧 Partial", "todo": "⬜ Not yet formalized"}
KINDS = ("Definition", "Lemma", "Theorem")
NUMBERED = re.compile(r"\d+\.\d+")
ROMAN = {1: "I", 2: "II", 3: "III"}


def is_numbered(item: dict) -> bool:
    return NUMBERED.fullmatch(item["ref"]) is not None


# --------------------------------------------------------------------------
# Lean declaration scanning
# --------------------------------------------------------------------------

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|public|nonrec|partial|unsafe|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque|irreducible_def)\s+"
    r"([^\s:({\[]+)"
)
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:noncomputable\s+|public\s+)*section\b\s*(\S*)")
END = re.compile(r"^\s*end\b\s*(\S*)")

Decls = Dict[str, List[Tuple[str, int]]]  # full name -> [(path, line)]


def scan_declarations(root: Path = ROOT) -> Decls:
    decls: Decls = defaultdict(list)
    for path in sorted((root / LEAN_DIR).rglob("*.lean")):
        rel = path.relative_to(root).as_posix()
        stack: List[Tuple[str, str]] = []  # (kind, name)
        for lineno, line in enumerate(path.read_text().splitlines(), 1):
            m = NAMESPACE.match(line)
            if m:
                stack.append(("ns", m.group(1)))
                continue
            m = SECTION.match(line)
            if m and not line.lstrip().startswith("section_"):
                stack.append(("sec", m.group(1)))
                continue
            m = END.match(line)
            if m and stack and not line.lstrip().startswith("end_"):
                stack.pop()
                continue
            m = DECL.match(line)
            if m:
                name = m.group(1)
                prefix = ".".join(n for k, n in stack if k == "ns")
                if name.startswith("_root_."):
                    full = name[len("_root_."):]
                else:
                    full = f"{prefix}.{name}" if prefix else name
                decls[full].append((rel, lineno))
    return decls


def resolve(decls: Decls, ref: str, default_module: str) -> Tuple[str, int, str]:
    """Resolve `name` or `path/to/File.lean:name` to (path, line, full_name)."""
    path_hint: Optional[str] = None
    name = ref
    if ".lean:" in ref:
        path_hint, name = ref.split(".lean:", 1)
        path_hint += ".lean"
    hits = [
        (p, ln, full)
        for full, locs in decls.items()
        if full == name or full.endswith("." + name)
        for p, ln in locs
    ]
    if path_hint:
        hits = [h for h in hits if h[0] == path_hint]
    elif len({h[0] for h in hits}) > 1:
        local = [h for h in hits if h[0] == default_module]
        if local:
            hits = local
    if not hits:
        where = path_hint or "any Lean file"
        raise LookupError(f"declaration `{name}` not found in {where}")
    if len(hits) > 1:
        # Prefer the exact/shortest qualified match, e.g. `Foo.bar` over `X.Foo.bar` duplicates.
        exact = [h for h in hits if h[2] == name]
        if len(exact) == 1:
            return exact[0]
        files = sorted({f"{h[0]}:{h[1]} ({h[2]})" for h in hits})
        raise LookupError(f"declaration `{name}` is ambiguous: " + ", ".join(files)
                          + " — qualify it as `path/to/File.lean:name`")
    return hits[0]


def short_name(ref: str) -> str:
    return ref.split(".lean:", 1)[1] if ".lean:" in ref else ref


# --------------------------------------------------------------------------
# Validation
# --------------------------------------------------------------------------

def github_slug(heading: str) -> str:
    s = heading.strip().lower()
    s = re.sub(r"[^\w\- ]", "", s)
    return s.replace(" ", "-")


def validate(data: dict, decls: Decls) -> Tuple[List[str], Dict[Tuple[int, int, str], Tuple[str, int]]]:
    errors: List[str] = []
    links: Dict[Tuple[int, int, str], Tuple[str, int]] = {}
    fidelity_anchors = set()
    if FIDELITY.exists():
        for line in FIDELITY.read_text().splitlines():
            m = re.match(r"#+\s+(.*)", line)
            if m:
                fidelity_anchors.add(github_slug(m.group(1)))
    seen_refs = set()
    for ci, ch in enumerate(data["chapters"]):
        label = f"Chapter {ch['number']}"
        module = ch.get("module", "")
        if not (ROOT / module).is_file():
            errors.append(f"{label}: module `{module}` does not exist")
        for ii, it in enumerate(ch["items"]):
            where = f"{label}, item {it.get('ref', '?')}"
            for key in ("ref", "kind", "topic", "status"):
                if not it.get(key):
                    errors.append(f"{where}: missing `{key}`")
            if it.get("status") not in STATUSES:
                errors.append(f"{where}: status must be one of {STATUSES}, got {it.get('status')!r}")
            if it.get("kind") not in KINDS:
                errors.append(f"{where}: kind must be one of {KINDS}, got {it.get('kind')!r}")
            if is_numbered(it):
                if it["ref"] in seen_refs:
                    errors.append(f"{where}: duplicate numbered ref")
                seen_refs.add(it["ref"])
                if it["ref"].split(".")[0] != str(ch["number"]):
                    errors.append(f"{where}: numbered ref belongs to a different chapter")
            if it.get("status") in ("proved", "partial") and not it.get("lean"):
                errors.append(f"{where}: status `{it['status']}` requires at least one Lean declaration")
            for ref in it.get("lean", []):
                try:
                    p, ln, _ = resolve(decls, ref, module)
                    links[(ci, ii, ref)] = (p, ln)
                except LookupError as e:
                    errors.append(f"{where}: {e}")
            for anchor in re.findall(r"FIDELITY\.md#([\w-]+)", it.get("note", "")):
                if anchor not in fidelity_anchors:
                    errors.append(f"{where}: FIDELITY.md has no section `#{anchor}`")
    return errors, links


# --------------------------------------------------------------------------
# Counting
# --------------------------------------------------------------------------

def counts(items: List[dict]) -> Dict[str, int]:
    c = {s: 0 for s in STATUSES}
    for it in items:
        if is_numbered(it):
            c[it["status"]] += 1
    c["total"] = sum(c[s] for s in STATUSES)
    c["extra"] = sum(1 for it in items if not is_numbered(it))
    return c


def book_chapters(data: dict) -> List[dict]:
    return [ch for ch in data["chapters"] if ch["number"] > 0]


def pct(n: int, d: int) -> int:
    return round(100 * n / d) if d else 0


# --------------------------------------------------------------------------
# Markdown rendering
# --------------------------------------------------------------------------

def md_cell(s: str) -> str:
    return s.replace("|", "\\|")


def anchor(ch: dict) -> str:
    return "foundations" if ch["number"] == 0 else f"ch-{ch['number']:02d}"


def emoji_bar(c: Dict[str, int], width: int = 10) -> str:
    if not c["total"]:
        return ""
    raw = {s: width * c[s] / c["total"] for s in STATUSES}
    cells = {s: int(raw[s]) for s in STATUSES}
    for s in sorted(STATUSES, key=lambda s: raw[s] - cells[s], reverse=True)[: width - sum(cells.values())]:
        cells[s] += 1
    return "🟩" * cells["proved"] + "🟨" * cells["partial"] + "⬜" * cells["todo"]


def render_status(data: dict) -> str:
    c = counts([it for ch in book_chapters(data) for it in ch["items"]])
    return "\n".join([
        '<p align="center">',
        f'  <img src="docs/progress.svg" alt="Formalization progress: {c["proved"]} of {c["total"]} '
        f'numbered results proved, {c["partial"]} partial, {c["todo"]} not yet formalized" width="820">',
        "</p>",
        "",
        f'<p align="center"><b>{c["proved"]} / {c["total"]}</b> numbered definitions, lemmas &amp; theorems '
        f'proved ({pct(c["proved"], c["total"])}%) · <b>{c["partial"]}</b> partial · <b>{c["todo"]}</b> not yet formalized</p>',
    ])


def render_progress_table(data: dict) -> str:
    out = [
        f"Click a chapter to jump to its entries in the [full index](#full-index). "
        f"{EMOJI['proved']} proved · {EMOJI['partial']} partial (see [`FIDELITY.md`](FIDELITY.md)) · "
        f"{EMOJI['todo']} not yet formalized.",
        "",
        "| Ch. | Title | Progress | ✅ | 🚧 | ⬜ | Total |",
        "| ---: | --- | --- | :---: | :---: | :---: | :---: |",
    ]
    part = None
    for ch in book_chapters(data):
        if ch["part"] != part:
            part = ch["part"]
            out.append(f"| | **Part {ROMAN[part]}: {data['parts'][str(part)]}** | | | | | |")
        c = counts(ch["items"])
        out.append(
            f"| {ch['number']} | [{md_cell(ch['title'])}](#{anchor(ch)}) | {emoji_bar(c)} "
            f"| {c['proved']} | {c['partial']} | {c['todo']} | {c['total']} |"
        )
    c = counts([it for ch in book_chapters(data) for it in ch["items"]])
    out.append(
        f"| | **All chapters** | {emoji_bar(c)} | **{c['proved']}** | **{c['partial']}** "
        f"| **{c['todo']}** | **{c['total']}** |"
    )
    return "\n".join(out)


def render_full_index(data: dict, links) -> str:
    out = [
        "Every numbered **Definition**, **Lemma** and **Theorem** in Wasserman's *All of Statistics* "
        "(Chapters 1–24), with links to the Lean declarations that formalize it. Rows whose reference is not a "
        "plain number (e.g. `§2.2`) are unnumbered supporting results and are not counted in the totals. "
        "Informal examples, rules of thumb and exercises are omitted.",
        "",
        "> [!NOTE]",
        "> This section is generated from [`docs/index.json`](docs/index.json) by "
        "[`scripts/gen_docs.py`](scripts/gen_docs.py). Edit the JSON, not this README — see "
        "[`CONTRIBUTING.md`](CONTRIBUTING.md#updating-the-index-and-progress-chart).",
    ]
    part = None
    # Book chapters first, shared foundations (chapter 0) last.
    order = sorted(range(len(data["chapters"])), key=lambda i: (data["chapters"][i]["number"] == 0, i))
    for ci in order:
        ch = data["chapters"][ci]
        if ch["part"] != part:
            part = ch["part"]
            out += ["", f"### Part {ROMAN[part]}: {data['parts'][str(part)]}" if part else
                    "### Appendix: Shared Foundations"]
        c = counts(ch["items"])
        if ch["number"] == 0:
            heading = f"{ch['title']} (not a book chapter)"
            stats = f"{len(ch['items'])} supporting results"
        else:
            heading = f"Chapter {ch['number']}: {ch['title']}"
            stats = f"{c['proved']}/{c['total']} proved"
            if c["partial"]:
                stats += f", {c['partial']} partial"
            if c["extra"]:
                stats += f" · {c['extra']} supporting result{'s' if c['extra'] > 1 else ''}"
        out += [
            "",
            f'<a id="{anchor(ch)}"></a>',
            "",
            f"#### {heading}",
            "",
            f"{stats} · Module: [`{ch['module']}`]({ch['module']})" + (f" — {ch['summary']}" if ch.get("summary") else ""),
            "",
            "| Ref | Kind | Name / Topic | Status | Lean |",
            "| --- | --- | --- | --- | --- |",
        ]
        for ii, it in enumerate(ch["items"]):
            refs = [f"[`{short_name(r)}`]({links[(ci, ii, r)][0]}#L{links[(ci, ii, r)][1]})" for r in it.get("lean", [])]
            lean = ", ".join(refs) if refs else "—"
            if it.get("note"):
                lean += f" ({it['note']})"
            out.append(
                f"| {md_cell(it['ref'])} | {it['kind']} | {md_cell(it['topic'])} | {LABEL[it['status']]} | {md_cell(lean)} |"
            )
    return "\n".join(out)


def replace_block(text: str, name: str, body: str) -> str:
    begin = f"<!-- BEGIN GENERATED: {name} (scripts/gen_docs.py) -->"
    end = f"<!-- END GENERATED: {name} -->"
    pattern = re.compile(re.escape(begin) + r".*?" + re.escape(end), re.S)
    if not pattern.search(text):
        raise SystemExit(f"README.md is missing the `{name}` generated-block markers:\n  {begin}\n  {end}")
    return pattern.sub(lambda _: f"{begin}\n{body}\n{end}", text)


# --------------------------------------------------------------------------
# SVG rendering
# --------------------------------------------------------------------------

def xml(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")


def render_svg(data: dict) -> str:
    W, PAD, LABEL_W, COUNT_W = 820, 20, 330, 92
    BAR_X = PAD + LABEL_W
    BAR_W = W - BAR_X - COUNT_W - PAD
    ROW, PART_GAP = 20, 30
    allc = counts([it for ch in book_chapters(data) for it in ch["items"]])

    body: List[str] = []
    y = PAD

    def bar(x: float, y: float, w: float, h: float, c: Dict[str, int], radius: int) -> None:
        clip = f"clip{len(body)}"
        body.append(f'<clipPath id="{clip}"><rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{radius}"/></clipPath>')
        body.append(f'<g clip-path="url(#{clip})">')
        cx = x
        for s in STATUSES:
            sw = w * c[s] / c["total"] if c["total"] else 0
            if sw:
                body.append(f'<rect class="{s}" x="{cx:.1f}" y="{y}" width="{sw:.1f}" height="{h}">'
                            f'<title>{c[s]} {LABEL[s][2:].lower()}</title></rect>')
            cx += sw
        body.append("</g>")

    # Title + overall bar
    body.append(f'<text class="title" x="{PAD}" y="{y + 16}">Formalization progress</text>')
    body.append(f'<text class="sub" x="{W - PAD}" y="{y + 16}" text-anchor="end">'
                f'{allc["proved"]} / {allc["total"]} numbered results proved ({pct(allc["proved"], allc["total"])}%)</text>')
    y += 30
    bar(PAD, y, W - 2 * PAD, 22, allc, 6)
    y += 36
    lx = PAD
    for s, text in (("proved", f"Proved ({allc['proved']})"), ("partial", f"Partial ({allc['partial']})"),
                    ("todo", f"Not yet formalized ({allc['todo']})")):
        body.append(f'<rect class="{s}" x="{lx}" y="{y - 10}" width="12" height="12" rx="2"/>')
        body.append(f'<text class="legend" x="{lx + 18}" y="{y}">{text}</text>')
        lx += 18 + 8 * len(text) + 24
    y += 14

    part = None
    for ch in book_chapters(data):
        if ch["part"] != part:
            part = ch["part"]
            y += PART_GAP - 8
            body.append(f'<text class="part" x="{PAD}" y="{y}">PART {ROMAN[part]} · {xml(data["parts"][str(part)].upper())}</text>')
            body.append(f'<line class="rule" x1="{PAD}" y1="{y + 6}" x2="{W - PAD}" y2="{y + 6}"/>')
            y += 12
        c = counts(ch["items"])
        title = ch["title"] if len(ch["title"]) <= 46 else ch["title"][:45] + "…"
        body.append(f'<text class="num" x="{PAD + 18}" y="{y + 13}" text-anchor="end">{ch["number"]}</text>')
        body.append(f'<text class="label" x="{PAD + 26}" y="{y + 13}">{xml(title)}</text>')
        bar(BAR_X, y + 3, BAR_W, 12, c, 3)
        body.append(f'<text class="count" x="{W - PAD}" y="{y + 13}" text-anchor="end">{c["proved"]}/{c["total"]}'
                    + (f' <tspan class="partial-text">+{c["partial"]}</tspan>' if c["partial"] else "") + "</text>")
        y += ROW
    H = y + PAD - 4

    style = """
  text { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; fill: #1f2328; }
  .title { font-size: 16px; font-weight: 600; }
  .sub { font-size: 13px; fill: #59636e; }
  .legend { font-size: 12px; fill: #59636e; }
  .part { font-size: 11px; font-weight: 600; letter-spacing: .06em; fill: #59636e; }
  .num { font-size: 12px; fill: #59636e; font-variant-numeric: tabular-nums; }
  .label { font-size: 12.5px; }
  .count { font-size: 12px; font-variant-numeric: tabular-nums; }
  .partial-text { fill: #9a6700; }
  .rule { stroke: #d1d9e0; stroke-width: 1; }
  .bg { fill: #ffffff; stroke: #d1d9e0; }
  .proved { fill: #2da44e; } .partial { fill: #e3b341; } .todo { fill: #d1d9e0; }
  @media (prefers-color-scheme: dark) {
    text { fill: #f0f6fc; } .sub, .legend, .part, .num { fill: #9198a1; }
    .partial-text { fill: #e3b341; } .rule { stroke: #3d444d; }
    .bg { fill: #0d1117; stroke: #3d444d; } .todo { fill: #3d444d; }
  }"""
    return "\n".join([
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" '
        f'aria-label="Formalization progress: {allc["proved"]} of {allc["total"]} numbered results proved">',
        "<!-- Generated by scripts/gen_docs.py from docs/index.json. Do not edit by hand. -->",
        f"<style>{style}\n</style>",
        f'<rect class="bg" x="0.5" y="0.5" width="{W - 1}" height="{H - 1}" rx="8"/>',
        *body,
        "</svg>",
        "",
    ])


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="verify generated files are up to date; write nothing")
    args = ap.parse_args()

    try:
        data = json.loads(INDEX.read_text())
    except json.JSONDecodeError as e:
        print(f"error: {INDEX.relative_to(ROOT)} is not valid JSON: {e}", file=sys.stderr)
        return 1
    errors, links = validate(data, scan_declarations())
    if errors:
        print(f"error: {len(errors)} problem(s) in {INDEX.relative_to(ROOT)}:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    readme_old = README.read_text()
    readme_new = readme_old
    readme_new = replace_block(readme_new, "status", render_status(data))
    readme_new = replace_block(readme_new, "progress-table", render_progress_table(data))
    readme_new = replace_block(readme_new, "full-index", render_full_index(data, links))
    svg_new = render_svg(data)
    svg_old = SVG.read_text() if SVG.exists() else ""

    stale = [p.relative_to(ROOT).as_posix() for p, old, new in
             ((README, readme_old, readme_new), (SVG, svg_old, svg_new)) if old != new]
    if args.check:
        if stale:
            print("error: generated files are out of date: " + ", ".join(stale), file=sys.stderr)
            print("Run `python3 scripts/gen_docs.py` and commit the result.", file=sys.stderr)
            return 1
        print("Docs are up to date.")
        return 0
    README.write_text(readme_new)
    SVG.parent.mkdir(parents=True, exist_ok=True)
    SVG.write_text(svg_new)
    c = counts([it for ch in book_chapters(data) for it in ch["items"]])
    print(f"Updated {', '.join(stale) or 'nothing (already up to date)'} — "
          f"{c['proved']} proved, {c['partial']} partial, {c['todo']} pending of {c['total']}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Check the repository's Markdown evidence and Lean imports without building Lean.

Run python3 -B scripts/check_evidence.py from any directory. The syntax here
matches the project's inline links, explicit anchors and theorem tables.
Lean's declaration ranges and public API remain checked by lake test.
"""

import csv
import re
import sys
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from urllib.parse import unquote

from check_architecture import check_architecture
from check_lean_source import check_line

ROOT = Path(__file__).resolve().parents[1]
INDEX = "TheoremIndex.md"
HISTORY = Path("docs") / "TheoremHistory.tsv"
ID = r"[A-Z]+-[0-9]{3,}"
ENTRY = re.compile(rf"^### ({ID}) · ")
ANCHOR = re.compile(r'<a id="([^"]+)">')
LINK = re.compile(r"\]\(([^()\s]+)\)")
COVERAGE = re.compile(r"Chapter(\d+)Coverage\.md")


def prose(path: Path):
    """Keep line numbers and omit fenced examples and HTML comments."""
    fence = False
    comment = False
    for number, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
        if line.lstrip().startswith("```") and not comment:
            fence = not fence
            continue
        if fence:
            continue
        visible = ""
        while line:
            if comment:
                _, end, line = line.partition("-->")
                comment = not end
            else:
                text, start, line = line.partition("<!--")
                visible += text
                comment = bool(start)
        if visible:
            yield number, visible


def anchors(path: Path, rows: list[tuple[int, str]], errors: list[str]) -> set[str]:
    ids = set()
    for number, line in rows:
        for anchor in ANCHOR.findall(line):
            if anchor in ids:
                errors.append(f"{path}:{number}: duplicate anchor #{anchor}")
            ids.add(anchor)
    # Some links to the README use its heading text instead of explicit IDs.
    ids.update(re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-")
               for _, line in rows for title in re.findall(r"^#+ (.+)$", line))
    return ids


def check_links(root: Path, pages: dict, targets: dict, errors: list[str]) -> str:
    @lru_cache(maxsize=None)
    def resolve(dest: Path) -> Path | None:
        target = (root / dest).resolve()
        return target if target.is_relative_to(root) and target.exists() else None

    total = lines = 0
    for path, rows in pages.items():
        current = ""
        for number, row in rows:
            if row.startswith("## "):
                current = ""
            if path.name == INDEX and (heading := ENTRY.match(row)):
                current = heading[1]
            indexed = path.name == INDEX and row.startswith("| Lean 声明 |")
            if indexed and not re.fullmatch(r"\| Lean 声明 \| \[`[^`]+`\]\([^)]+\.lean#L\d+\) \|", row):
                errors.append(f"{path}:{number}: {current} malformed Lean declaration link")
            for match in LINK.finditer(row):
                url = match[1]
                if re.match(r"^(?:https?://|mailto:)", url):
                    continue
                total += 1
                file, _, anchor = unquote(url).partition("#")
                dest = path.parent / file if file else path
                target = resolve(dest)
                loc = f"{path}:{number}: {current + ' ' if current else ''}{url}"
                if target is None:
                    errors.append(f"{loc}: missing or non-local target")
                elif anchor and target.suffix == ".md":
                    if anchor not in targets.get(target.relative_to(root), set()):
                        errors.append(f"{loc}: missing Markdown anchor")
                elif anchor and target.suffix == ".lean":
                    lines += 1
                    if not re.fullmatch(r"L\d+", anchor):
                        errors.append(f"{loc}: expected #L followed by a line number")
                        continue
                    label = row[:match.start()].rsplit("[", 1)[-1]
                    error = check_line(target, int(anchor[1:]), label, indexed)
                    if error:
                        errors.append(f"{loc}: {error}")
    return f"{len(pages)} documents, {total} local links, {lines} Lean line references"


def chapter4_ids(history: Path) -> set[str]:
    """The reviewed v0.4.0 additions belong to Chapter 4. Later batches may mix chapters."""
    ids = set()
    with history.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE):
            if row["action"] == "add" and row["version"] in {"v0.4.0-dev", "v0.4.0"}:
                ids.add(row["id"])
            elif row["action"] == "retire":
                ids.discard(row["id"])
    return ids


def check_coverage(pages: dict, errors: list[str]) -> str:
    """Every source section must link back. Secondary references are allowed."""
    index = Path("docs") / INDEX
    entries = {}
    sources = defaultdict(set)
    current = anchor = ""
    for line, row in pages[index]:
        if row.startswith("## "):
            current = ""
        if match := ANCHOR.search(row):
            anchor = match[1]
        if heading := ENTRY.match(row):
            current = heading[1]
            if current in entries or anchor != current.lower():
                errors.append(f"{index}:{line}: {current} duplicate ID or mismatched anchor")
            entries[current] = line
        if current and row.startswith("| 来源 |"):
            for link in LINK.findall(row):
                file, _, section = link.partition("#")
                if COVERAGE.fullmatch(Path(file).name):
                    sources[Path(file).name].add((current, section))

    chapters = {p.name: p for p in pages if COVERAGE.fullmatch(p.name)}
    required = {f"Chapter{n}Coverage.md" for n in (2, 3, 4)}
    for missing in sorted((set(sources) | required) - chapters.keys()):
        errors.append(f"docs/{missing}: missing chapter coverage table")
    sizes = []
    for name, path in sorted(chapters.items()):
        # Chapter 2 records original sources in BookMap, not in coverage rows.
        chapter = COVERAGE.fullmatch(name)[1]
        section = ""
        actual = set()
        for line, row in pages[path]:
            for anchor in ANCHOR.findall(row):
                section = anchor
            for link in LINK.finditer(row):
                file, _, ref = link[1].partition("#")
                if Path(file).name != INDEX:
                    continue
                label = row[:link.start()].rsplit("[", 1)[-1]
                if any(token.lower() != ref for token in re.findall(ID, label)):
                    errors.append(f"{path}:{line}: ID in [{label}] disagrees with #{ref}")
                if not re.fullmatch(ID, ref.upper()):
                    continue
                uid = ref.upper()
                if uid not in entries:
                    errors.append(f"{path}:{line}: unknown theorem {uid}")
                actual.add((uid, section))
        expected = sources[name]
        for uid, section in sorted(expected - actual):
            errors.append(f"{index}:{entries[uid]}: {uid} missing backlink in {path}#{section}")
        cited = {uid for uid, _ in actual}
        sourced = {uid for uid, _ in expected}
        if chapter != "2":
            for uid in sorted(cited - sourced):
                errors.append(f"{path}: {uid} has no source in {index} for this chapter")
        if chapter == "4":
            # The checks above diagnose a missing link in either direction.
            # History still identifies the theorem if both links disappear.
            required_ids = chapter4_ids(ROOT / HISTORY)
            if not required_ids:
                errors.append(f"{HISTORY}: no active v0.4.0 additions for {path}")
            for uid in sorted(required_ids - sourced - cited):
                errors.append(f"{HISTORY}: {uid} missing both source in {index} and backlink in {path}")
        if not cited:
            errors.append(f"{path}: no theorem links found")
        details = "BookMap" if chapter == "2" else f"{len(expected)} source links"
        sizes.append(f"Ch.{chapter}: {len(cited)} IDs ({details})")
    if not entries:
        errors.append(f"{index}: empty theorem index")
    return f"{len(entries)} indexed theorems, " + ", ".join(sizes)


def main() -> int:
    errors = []
    paths = [Path("README.md"), Path("CHANGELOG.md")]
    paths += sorted(p.relative_to(ROOT) for p in (ROOT / "docs").glob("*.md"))
    pages = {p: list(prose(ROOT / p)) for p in paths}
    targets = {p: anchors(p, rows, errors) for p, rows in pages.items()}
    print("Evidence:", check_links(ROOT, pages, targets, errors))
    print("Coverage:", check_coverage(pages, errors))
    print("Architecture:", check_architecture(ROOT, errors))
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        print(f"Evidence check failed (errors: {len(errors)})", file=sys.stderr)
        return 1
    print("Evidence check passed.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, UnicodeError, KeyError) as exc:
        sys.exit(f"Cannot read evidence: {exc}")

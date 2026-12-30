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
from check_lean_source import DECL, check_line, lean_lines

ROOT = Path(__file__).resolve().parents[1]
INDEX = "TheoremIndex.md"
HISTORY = Path("docs") / "TheoremHistory.tsv"
CHAPTERS = Path("docs") / "TheoremChapters.tsv"
# These reviewed batches predate explicit chapter registration. A later
# version tells us that registration is needed, never which chapter to use.
CHAPTER4_BATCH = {"v0.4.0-dev", "v0.4.0"}
LEGACY_BATCHES = {f"v0.{n}.0{suffix}" for n in range(1, 5) for suffix in ("", "-dev")}
ID = r"[A-Z]+-[0-9]{3,}"
ENTRY = re.compile(rf"^### ({ID}) · ")
ANCHOR = re.compile(r'<a id="([^"]+)">')
LINK = re.compile(r"\]\(([^()\s]+)\)")
# Treat escaped characters, inline math and code as opaque for bracket pairing.
# For example, the closing bracket of $(-\infty,0]$ is part of the formula.
INLINE_TOKEN = re.compile(r"\\.|\$(?:\\.|[^$\\])*\$|`[^`]*`|\[|" + LINK.pattern + r"|\]")
COVERAGE = re.compile(r"Chapter(\d+)Coverage\.md")
CASES = Path("docs/Assumptions.md")
CASE_SOURCES = Path("docs/CounterexampleLinks.tsv")
# Match the registration itself, not headings that merely discuss a case.
# Chinese numerals need a delimiter or a connective, as in 反例一至三 and
# 反例二十八的系统. A descriptive title like 反例一览 has no case number.
NUM = r"(?:[0-9]+|[零一二三四五六七八九十百]+(?=$|[^\w]|[至到与及和的]|汇总|主声明|联合命题|总命题))"
CASE_ENTRY = re.compile(
    rf"^(?:#+ (?:例 [\d.、]+ 与)?|\*\*)反例\s*({NUM})(\s*的限制版本)?(?=\s|。|\*|·|$)"
)
CASE_DIRECT = re.compile(rf"(?:反例|负例)\s*({NUM})")
CASE_LABEL = re.compile(rf"(?:反例|负例)\s*({NUM})|^\s*([0-9]+)(?=\s|$|[、·–—-])")
CASE_NEXT = re.compile(rf"\s*(至|到|[-–—、，,与及和])\s*(?:(?:反例|负例)\s*)?({NUM})")


def case_number(text: str) -> int:
    """Arabic numbers and the Chinese numerals used by the early chapters."""
    if text.isdecimal():
        return int(text)
    total = digit = 0
    for char in text:
        if char in "百十":
            total += (digit or 1) * (100 if char == "百" else 10)
            digit = 0
        else:
            digit = "零一二三四五六七八九".index(char)
    return total + digit


def case_registry(rows, errors: list[str]) -> dict[str, int]:
    """Bind each explicit anchor to the next visible registration, never to its suffix."""
    registry = {}
    primary = {}
    pending = None
    for line, text in rows:
        if not text.strip():
            continue
        entry = CASE_ENTRY.match(text)
        if entry:
            n = case_number(entry[1])
            loc = f"{CASES}:{line}: counterexample {n}"
            if not pending:
                errors.append(f"{loc} missing preceding explicit anchor")
            else:
                registry[pending] = n
            if not entry[2]:  # A restricted variant shares its original number.
                if n in primary:
                    errors.append(f"{loc} already registered on line {primary[n]}")
                primary[n] = line
        anchor = ANCHOR.match(text.strip())
        pending = anchor[1] if anchor else None
    for anchor, n in registry.items():
        if n not in primary:
            errors.append(f"{CASES}#{anchor}: counterexample {n} has no primary registration")
    return registry


def check_case_label(label: str, anchor: str, loc: str, registry: dict[str, int],
                     numbers: set[int], errors: list[str]) -> None:
    """A group link opens its first case. Every referenced case must exist."""
    first = CASE_LABEL.search(label)
    if not first:
        return  # Descriptive links still undergo the ordinary anchor check.
    n = case_number(first[1] or first[2])
    target = registry.get(anchor)
    if target != n:
        actual = f"counterexample {target}" if target is not None else "no registered counterexample"
        errors.append(f"{loc}: [{label}] displays counterexample {n}, target has {actual}")
        return
    case_group(label, n, first.end(), numbers, loc, errors)


def case_group(label: str, n: int, pos: int, numbers: set[int], loc: str,
               errors: list[str]) -> list[int]:
    """Validate a list or range before expanding it, including in direct Lean links."""
    cases = [n]
    while part := CASE_NEXT.match(label, pos):
        end = case_number(part[2])
        if part[1] in ("至", "到", "-", "–", "—"):
            # Bound the work by the register, even for malformed large endpoints.
            if end < n or sum(n <= k <= end for k in numbers) != end - n + 1:
                errors.append(f"{loc}: [{label}] invalid counterexample range {n}–{end}")
            else:
                cases.extend(range(n + 1, end + 1))
        elif end not in numbers:
            errors.append(f"{loc}: [{label}] unknown counterexample {end}")
        else:
            cases.append(end)
        n, pos = end, part.end()
    return cases


def case_sources(root: Path, numbers: set[int], errors: list[str]) -> dict:
    """Resolve reviewed (case, role, path, name) rows without trusting the prose links."""
    @lru_cache(maxsize=None)
    def declarations(path):
        names = defaultdict(list)
        for line, text in enumerate(lean_lines(path), 1):
            match = DECL.match(text.strip())
            if match and match[2]:
                names[match[2]].append((line, match[1]))
        return names

    sources = defaultdict(dict)
    with (root / CASE_SOURCES).open(encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows, None) != ["case", "role", "path", "declaration"]:
            errors.append(f"{CASE_SOURCES}: expected case, role, path, declaration")
        for line, row in enumerate(rows, 2):
            loc = f"{CASE_SOURCES}:{line}"
            if len(row) != 4 or not re.fullmatch(r"[1-9][0-9]*", row[0]):
                errors.append(f"{loc}: invalid counterexample source row")
                continue
            number, role, file, name = row
            n = int(number)
            if n not in numbers:
                errors.append(f"{loc}: counterexample {n} missing from {CASES}")
                continue
            role, sep, suffix = role.partition(":")
            if role not in ("main", "support", "module") or (role == "module") != (name == "-"):
                errors.append(f"{loc}: invalid evidence role or declaration")
                continue
            purposes = tuple(s.strip() for s in suffix.split("|")) if sep else ()
            if (sep and role != "support") or "" in purposes or len(set(purposes)) != len(purposes):
                errors.append(f"{loc}: invalid support purpose")
                continue
            path = (root / file).resolve()
            if (not path.is_relative_to(root) or path.relative_to(root).as_posix() != file
                    or path.suffix != ".lean" or not path.is_file()):
                errors.append(f"{loc}: invalid Lean path {file}")
                continue
            at = None
            if role != "module":
                found = declarations(path).get(name, [])
                if len(found) != 1:
                    errors.append(f"{loc}: expected one {file} declaration named {name}, found {len(found)}")
                    continue
                at, kind = found[0]
                canonical = re.fullmatch(r"counterexample([0-9]+)", name)
                if canonical and (canonical[1] != number or role != "main"):
                    errors.append(f"{loc}: {name} cannot be {role} for counterexample {n}")
                    continue
                if role == "main" and kind not in ("theorem", "lemma"):
                    errors.append(f"{loc}: main counterexample evidence must be a theorem or lemma")
                    continue
            key = (path, at)
            if key in sources[n]:
                errors.append(f"{loc}: duplicate target for counterexample {n}: {file} {name}")
                continue
            # A single support target may omit a purpose. With several targets
            # the labels must distinguish them, including aliases for one proof.
            if role == "support":
                for other, labels, dest in sources[n].values():
                    if other == role and (not labels or not purposes or set(labels).intersection(purposes)):
                        errors.append(f"{loc}: ambiguous support purpose for counterexample {n} with {dest}")
            sources[n][key] = (role, purposes, f"{file} {name}")
    return sources


def check_case_source(label: str, target: Path, line: int | None, loc: str,
                      sources: dict, numbers: set[int], errors: list[str]) -> None:
    """A bare quantity like [600 steps] is not a counterexample reference."""
    match = CASE_DIRECT.search(label)
    if not match:
        return
    first = case_number(match[1])
    role = "main"
    purpose = ""
    prefix = label[:match.start()].rstrip()
    suffix = label[match.end():].strip()
    if line is None:
        role = "module"
    elif prefix.endswith(("复用", "复验")) or suffix.startswith("的"):
        role = "support"
        purpose = suffix[1:].strip() if suffix.startswith("的") else prefix[-2:]

    for n in case_group(label, first, match.end(), numbers, loc, errors):
        allowed = {key: dest for key, (r, labels, dest) in sources.get(n, {}).items()
                   if r == role and (not labels or purpose in labels)}
        if (target, line) not in allowed:
            detail = ", ".join(sorted(allowed.values())) or f"no {role} entry in {CASE_SOURCES}"
            errors.append(f"{loc}: [{label}] counterexample {n} expected {role}: {detail}")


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


def inline_links(row: str):
    """Yield complete labels and targets for this project's single-line links."""
    starts = []
    for token in INLINE_TOKEN.finditer(row):
        if token[0] == "[":
            starts.append(token.end())
        elif token[0].startswith("]") and starts:
            start = starts.pop()
            if token[1] is not None:
                yield row[start:token.start()], token[1]


def check_links(root: Path, pages: dict, targets: dict, errors: list[str]) -> str:
    @lru_cache(maxsize=None)
    def resolve(dest: Path) -> Path | None:
        target = (root / dest).resolve()
        return target if target.is_relative_to(root) and target.exists() else None

    registry = case_registry(pages.get(CASES, []), errors)
    numbers = set(registry.values())
    sources = case_sources(root, numbers, errors)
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
            for label, url in inline_links(row):
                if re.match(r"^(?:https?://|mailto:)", url):
                    continue
                total += 1
                file, _, anchor = unquote(url).partition("#")
                dest = path.parent / file if file else path
                target = resolve(dest)
                loc = f"{path}:{number}: {current + ' ' if current else ''}{url}"
                if target is None:
                    errors.append(f"{loc}: missing or non-local target")
                elif target.suffix == ".md":
                    page = target.relative_to(root)
                    if anchor and anchor not in targets.get(page, set()):
                        errors.append(f"{loc}: missing Markdown anchor")
                    elif page == CASES:
                        check_case_label(label, anchor, loc, registry, numbers, errors)
                elif target.suffix == ".lean":
                    if not anchor:
                        check_case_source(label, target, None, loc, sources, numbers, errors)
                        continue
                    lines += 1
                    if not re.fullmatch(r"L\d+", anchor):
                        errors.append(f"{loc}: expected #L followed by a line number")
                        continue
                    error = check_line(target, int(anchor[1:]), label, indexed)
                    if error:
                        errors.append(f"{loc}: {error}")
                    else:
                        check_case_source(label, target, int(anchor[1:]), loc, sources, numbers, errors)
    return (f"{len(pages)} documents, {total} local links, {lines} Lean line references, "
            f"{len(numbers)} registered counterexamples")


def expected_chapters(history: Path, registry: Path, errors: list[str]) -> dict[str, set[str]]:
    """Build chapter obligations independently of both Markdown directions."""
    added = {}
    retired = set()
    with history.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE):
            if row["action"] == "add":
                added[row["id"]] = row["version"]
            elif row["action"] == "retire":
                retired.add(row["id"])

    # One row per membership. Rename and revise keep the ID. An association
    # may remain in the register after retirement without requiring a link.
    members = defaultdict(set)
    with registry.open(encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows, None) != ["id", "chapter"]:
            errors.append(f"{CHAPTERS}: expected TSV header id, chapter")
        for line, fields in enumerate(rows, 2):
            if (len(fields) != 2 or not re.fullmatch(ID, fields[0])
                    or not re.fullmatch(r"[1-9][0-9]*", fields[1])):
                errors.append(f"{CHAPTERS}:{line}: expected a theorem ID and a chapter number")
                continue
            uid, chapter = fields
            if uid not in added:
                errors.append(f"{CHAPTERS}:{line}: {uid} has no add event in {HISTORY}")
            elif chapter in members[uid]:
                errors.append(f"{CHAPTERS}:{line}: duplicate assignment {uid} to chapter {chapter}")
            else:
                members[uid].add(chapter)

    expected = defaultdict(set)
    for uid, version in added.items():
        if uid in retired:
            continue
        if version in CHAPTER4_BATCH:
            expected["4"].add(uid)
        if version not in LEGACY_BATCHES and uid not in members:
            errors.append(f"{HISTORY}: {uid} missing chapter assignment in {CHAPTERS}")
        for chapter in members.get(uid, ()):
            expected[chapter].add(uid)
    return dict(expected)


def check_coverage(pages: dict, errors: list[str], *, root: Path = ROOT) -> str:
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
            for _, link in inline_links(row):
                file, _, section = link.partition("#")
                if COVERAGE.fullmatch(Path(file).name):
                    sources[Path(file).name].add((current, section))

    chapters = {p.name: p for p in pages if COVERAGE.fullmatch(p.name)}
    obligations = expected_chapters(root / HISTORY, root / CHAPTERS, errors)
    required = {f"Chapter{n}Coverage.md" for n in {"2", "3", "4", "5", *obligations}}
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
            for label, link in inline_links(row):
                file, _, ref = link.partition("#")
                if Path(file).name != INDEX:
                    continue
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
        # A matched pair of Markdown sets can still be missing the same ID.
        # Check membership per chapter, so a second chapter cannot mask it.
        required_ids = obligations.get(chapter, set())
        for uid in sorted(required_ids - sourced - cited):
            errors.append(f"{HISTORY}, {CHAPTERS}: {uid} missing both source in {index} "
                          f"and backlink in {path}")
        if chapter not in {"2", "3"}:
            for uid in sorted((sourced | cited) - required_ids):
                errors.append(f"{path}: {uid} has no active assignment for chapter {chapter} "
                              f"in {HISTORY} or {CHAPTERS}")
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

"""Line-preserving checks for the Lean syntax used in the project's links."""

import re
from functools import lru_cache
from pathlib import Path

# A closed string can contain either comment delimiter. Within a block
# comment only the two nesting delimiters are tokens.
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|--|/-')
BLOCK = re.compile(r'/-|-/')
DECL = re.compile(
    r"^(?:@\[[^\]]+\]\s*|(?:private|protected|public|noncomputable|unsafe)\s+)*"
    r"(?:(theorem|lemma|def|structure|abbrev|inductive|class|instance)\s+([^\s:({\[]+)"
    r"|(example)\b)"
)


@lru_cache(maxsize=None)
def lean_lines(path: Path) -> list[str]:
    """Mask comments, retaining original line numbers for diagnostics."""
    lines = []
    depth = 0
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        pieces = []
        pos = 0
        while match := (BLOCK if depth else TOKEN).search(line, pos):
            if not depth:
                pieces.append(line[pos:match.start()])
            pos = match.end()
            token = match[0]
            if token == "--":
                pos = len(line)
                break
            if token == "/-":
                depth += 1
                pieces.append(" ")
            elif token == "-/":
                depth -= 1
            else:
                pieces.append(token)
        if not depth:
            pieces.append(line[pos:])
        lines.append("".join(pieces))
    return lines


def check_line(path: Path, number: int, label: str, indexed: bool) -> str | None:
    """Check a declaration start and, where given, its explicit identifier."""
    lines = lean_lines(path)
    if not 1 <= number <= len(lines):
        return f"line outside file (1..{len(lines)})"
    line = lines[number - 1].strip()
    match = DECL.match(line)
    # A link to a named structure field may point at its own type signature.
    field = re.fullmatch(r"`[\w.']+\.([\w']+)`", label)
    if not match:
        if not indexed and field and re.match(re.escape(field[1]) + r"\s*:(?!=)", line):
            return None
        return "expected a Lean declaration at this line"
    name = match[2] or match[3]
    if indexed and match[1] not in ("theorem", "lemma"):
        return f"expected a theorem or lemma, found {name}"
    ident = re.fullmatch(r"`([\w.₀-₉']+)`", label)
    if indexed and not ident:
        return "missing indexed declaration name"
    if ident:
        expected = ident[1]
        if not (("." + expected).endswith("." + name) or
                (not indexed and ("." + name).endswith("." + expected))):
            return f"expected {expected}, found {name}"
    return None

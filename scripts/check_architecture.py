"""Check the direct project imports in the architecture appendix and public entry point."""

import re
from itertools import zip_longest
from pathlib import Path

from check_lean_source import lean_lines

LIB = "ILeanSafeAutonomyCBF"
ARCH = "docs/Architecture.md"
ENTRY = LIB + ".lean"


def _imports(root: Path, path: Path, errors: list[str]) -> dict[str, bool]:
    """Read Lean's import header, preserving order and public visibility."""
    result = {}
    for number, line in enumerate(lean_lines(path), 1):
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        m = re.fullmatch(r"(public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", line)
        if not m:
            if re.match(r"(?:(?:public|meta|private)\s+)*import\b", line):
                errors.append(f"{path.relative_to(root)}:{number}: unsupported import: {line}")
                continue
            break
        module = m[2]
        if module == LIB:
            errors.append(f"{path.relative_to(root)}:{number}: imports the library root {LIB}")
        if not module.startswith(LIB + "."):
            continue
        key = module.removeprefix(LIB + ".").replace(".", "/")
        if key in result:
            errors.append(f"{path.relative_to(root)}:{number}: duplicate import {module}")
        result[key] = bool(m[1])
    return result


def _appendix(arch: str, errors: list[str]) -> dict[str, tuple[int, set[str]]]:
    """Parse the module tables in order, including planned dependencies."""
    modules = {}
    in_appendix = False
    in_table = False
    for number, line in enumerate(arch.splitlines(), 1):
        if not in_appendix:
            in_appendix = '<a id="modules">' in line
            continue
        if not line.startswith("|"):
            in_table = False
            continue
        cells = [s.strip() for s in line.strip("|").split("|")]
        if cells[0] == "目标文件":
            in_table = True
            continue
        if not in_table or cells[0].startswith("-"):
            continue
        loc = f"{ARCH}:{number}"
        if len(cells) != 3 or not re.fullmatch(r"`[\w/]+`", cells[0]):
            errors.append(f"{loc}: malformed module row {line}")
            continue
        key = cells[0].strip("`")
        refs = re.findall(r"`([\w/]+)`", cells[2])
        if cells[2] != "仅 Mathlib" and not re.fullmatch(r"`[\w/]+`(?:、\s*`[\w/]+`)*", cells[2]):
            errors.append(f"{loc}: malformed dependencies for {key}: {cells[2]}")
        if key in modules or len(refs) != len(set(refs)):
            errors.append(f"{loc}: duplicate module or dependency for {key}")
        for dep in refs:
            if dep not in modules:
                errors.append(f"{loc}: {key} -> {dep}: unknown or not earlier in the appendix")
        modules[key] = number, set(refs)
    if not modules:
        errors.append(f"{ARCH}: no dependency tables under #modules")
    return modules


def _entry_docs(arch: str, readme: str, direct: list[str], errors: list[str]) -> None:
    """Both examples list exactly the ordered public imports in the root file."""
    expected = [key.replace("/", ".") for key in direct]
    row = next((line for line in arch.splitlines() if "直接导入的模块为" in line), "")
    names = re.findall(r"`([\w.]+)`", row.partition("直接导入的模块为")[2])
    block = re.search(r"<summary>[^<]*?导入语句</summary>\s+```lean\n(.*?)\n```", readme, re.S)
    snippet = block[1].splitlines() if block else []
    imports = [f"import {LIB}.{name}" for name in expected]
    for doc, actual, wanted in [(ARCH, names, expected), ("README.md", snippet, imports)]:
        for pos, (a, b) in enumerate(zip_longest(actual, wanted), 1):
            if a != b:
                errors.append(f"{doc}: import {pos} differs from {ENTRY}: {a} vs {b}")
                break


def _counts(arch: str, readme: str, direct: int, actual: int, edges: int,
            planned: int, future: int, errors: list[str]) -> None:
    """Match current totals, leaving the individual historical releases alone."""
    for doc, source, pattern, counts in [
        (ARCH, arch, r"^\| 当前已实现 \| (\d+) \| (\d+) \|", (actual, edges)),
        (ARCH, arch, r"^\| 规划中[^|]*\| (\d+) \| (\d+) \|", (planned, future)),
        (ARCH, arch, r"(\d+) 个模块和 (\d+) 条直接依赖", (actual + planned, edges + future)),
        (ARCH, arch, r"主库共 \[?(\d+) 个专题模块.*?(\d+) 条项目内直接依赖", (actual, edges)),
        (ARCH, arch, r"直接导入 (\d+) 个专题模块，传递覆盖全部 (\d+) 个专题模块", (direct, actual)),
        ("README.md", readme, r"(?:开发版|候选版|正式版)共 (\d+) 个专题模块", (actual,)),
        ("README.md", readme, r"(\d+) 个模块的导入语句", (direct,)),
        ("README.md", readme, r"直接公开导入以下 (\d+) 个模块，传递覆盖\[?全部 (\d+) 个专题模块",
         (direct, actual)),
    ]:
        match = re.search(pattern, source.replace("**", ""), re.M)
        if not match:
            errors.append(f"{doc}: missing module statistics matching {pattern}")
        elif tuple(map(int, match.groups())) != counts:
            errors.append(f"{doc}: {match[0]} — expected {counts}")


def check_architecture(root: Path, errors: list[str]) -> str:
    """Validate the design DAG and compare the implemented subgraph with Lean."""
    arch = (root / ARCH).read_text(encoding="utf-8-sig")
    readme = (root / "README.md").read_text(encoding="utf-8-sig")
    documented = _appendix(arch, errors)
    sources = root / LIB
    actual = {f.relative_to(sources).with_suffix("").as_posix(): _imports(root, f, errors)
              for f in sorted(sources.rglob("*.lean"))}
    for key, deps in actual.items():
        source = f"{LIB}/{key}.lean"
        if key not in documented:
            errors.append(f"{source}: module missing from {ARCH}")
            continue
        line, expected = documented[key]
        for dep in sorted(expected ^ deps.keys()):
            side = "only documented" if dep in expected else "only imported"
            errors.append(f"{ARCH}:{line}: {key} -> {dep} {side} (compare {source})")
        for dep in sorted(deps.keys() - actual.keys()):
            errors.append(f"{source}: missing source for {dep}")

    direct = _imports(root, root / ENTRY, errors)
    for key, public in direct.items():
        if not public or key not in actual:
            errors.append(f"{ENTRY}: expected public import of existing module {key}")
    seen = set()
    pending = list(direct)
    while pending:
        key = pending.pop()
        if key not in seen:
            seen.add(key)
            pending.extend(dep for dep, public in actual.get(key, {}).items() if public)
    for key in sorted(actual.keys() - seen):
        errors.append(f"{ENTRY}: no public import path to {key}")
    _entry_docs(arch, readme, list(direct), errors)
    planned = documented.keys() - actual.keys()
    edges = sum(map(len, actual.values()))
    future = sum(len(documented[key][1]) for key in planned)
    _counts(arch, readme, len(direct), len(actual), edges, len(planned), future, errors)
    return (f"{len(actual)} modules, {edges} direct edges, {len(planned)} planned modules "
            f"with {future} edges, {len(direct)} public root imports")

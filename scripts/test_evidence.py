"""Exercise the real evidence checker in an isolated copy of the project."""

import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from check_evidence import (CASES, CASE_SOURCES, CHAPTERS, HISTORY, INDEX, anchors, check_coverage,
                            check_links, expected_chapters, prose)
from check_lean_source import check_line, lean_lines

ROOT = Path(__file__).resolve().parents[1]


def drop_links(uid, chapter, section):
    """Remove only the two Markdown destinations, keeping the displayed text."""
    coverage = f"Chapter{chapter}Coverage.md"

    def drop_source(text):
        before, heading, rest = text.partition(f"### {uid} · ")
        entry, sep, after = rest.partition("\n### ")
        target = re.escape(f"{coverage}#{section}")
        entry = re.sub(rf"\[([^\]]+)\]\({target}\)", r"\1", entry)
        return before + heading + entry + sep + after

    def drop_backlink(text):
        return text.replace(f"[{uid}](TheoremIndex.md#{uid.lower()})", uid, 1)

    return {"TheoremIndex.md": drop_source, coverage: drop_backlink}


class CaseLinkTests(unittest.TestCase):
    """Numbered links are resolved against the register, not the URL spelling."""

    records = """<a id="legacy"></a>
**反例一** 说明
<a id="old"></a>

### 例 3.3、3.4 与反例四十一 · 说明
<a id="limit"></a>
## 反例 118 的限制版本 · 说明
<a id="first"></a>
## 反例 118 · 说明
<a id="pacbf-118"></a>
## 反例 119 · 说明
<a id="end"></a>
### 反例 120 · 说明
<a id="general"></a>
#### 高阶初值正例与反例 42 对照
"""

    def diagnostics(self, text, *, records=None, sources=""):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            (root / CASES.parent).mkdir()
            (root / CASES).write_text(records or self.records, encoding="utf-8")
            (root / CASE_SOURCES).write_text("case\trole\tpath\tdeclaration\n" + sources,
                                             encoding="utf-8")
            if sources:
                for src in ("A.lean", "B.lean"):
                    (root / src).write_text(
                        "-- theorem counterexample118\n"
                        "theorem counterexample118 : True := trivial\n"
                        "theorem first_hold : True := trivial\n"
                        "def model := 0\nnamespace C\ndef repeated := 0\nend C\ndef repeated := 1\n",
                        encoding="utf-8")
            (root / "README.md").write_text(text, encoding="utf-8")
            pages = {p: list(prose(root / p)) for p in (CASES, Path("README.md"))}
            errors = []
            targets = {p: anchors(p, rows, errors) for p, rows in pages.items()}
            check_links(root, pages, targets, errors)
            return errors

    def test_numbered_lean_targets(self):
        rows = ("118\tmain\tA.lean\tcounterexample118\n"
                "118\tsupport\tA.lean\tfirst_hold\n"
                "118\tmodule\tA.lean\t-\n"
                "119\tmodule\tA.lean\t-\n")

        def check(text):
            return self.diagnostics(text, sources=rows)

        self.assertEqual(check(
            "[反例一百一十八](A.lean#L2) [反例 118 汇总](A.lean#L2) "
            "[复用反例 118](A.lean#L3) [反例 118 的首段](A.lean#L3) "
            "[反例 118–119](A.lean) [600 步](B.lean#L2)"), [])
        for bad in ("[反例一百一十八汇总](B.lean#L2)",  # Same declaration name, wrong file.
                    "[反例 118](A.lean#L3)",  # Even registered support is not the main proof.
                    "[反例 118 的首段](A.lean#L2)",
                    "[反例 118–120](A.lean)", "[反例 118](B.lean)",
                    "[负例 120](A.lean#L2)", "[采样反例 118](A.lean#L4)"):
            with self.subTest(link=bad):
                errors = check(bad)
                self.assertEqual(len(errors), 1)
                self.assertIn("expected", errors[0])

    def test_invalid_case_sources(self):
        source = "118\tmain\tA.lean\tcounterexample118\n"
        for rows, detail in (
            (source * 2, "duplicate target"),
            (source.replace("118\t", "119\t"), "counterexample118 cannot be main"),
            (source.replace("118\t", "111\t"), "counterexample 111 missing"),
            (source.replace("A.lean", "../A.lean"), "invalid Lean path"),
            (source.replace("main", "other"), "invalid evidence role"),
            (source.replace("counterexample118", "missing"), "found 0"),
            (source.replace("counterexample118", "model"), "theorem or lemma"),
            (source.replace("counterexample118", "repeated"), "found 2"),
        ):
            with self.subTest(record=rows):
                errors = self.diagnostics("", sources=rows)
                self.assertEqual(len(errors), 1)
                self.assertIn(detail, errors[0])

    def test_support_purposes(self):
        first = "118\tsupport:首段|安全前缀\tA.lean\tfirst_hold\n"
        second = "118\tsupport:复用\tB.lean\tfirst_hold\n"
        self.assertEqual(self.diagnostics(
            "[反例 118 的首段](A.lean#L3) [负例一百一十八的安全前缀](A.lean#L3) "
            "[复用反例 118](B.lean#L3)", sources=first + second), [])
        for bad in ("[反例 118 的安全前缀](B.lean#L3)", "[复用反例 118](A.lean#L3)",
                    "[反例 118 的未登记用途](B.lean#L3)"):
            with self.subTest(link=bad):
                error, = self.diagnostics(bad, sources=first + second)
                self.assertIn("expected support", error)
        for role in ("support", "support:首段", "support:复用|安全前缀"):
            with self.subTest(role=role):
                error, = self.diagnostics("", sources=first + second.replace("support:复用", role))
                self.assertIn("ambiguous support purpose", error)
        for role in ("main:首段", "support:", "support:首段|", "support:首段|首段"):
            with self.subTest(role=role):
                error, = self.diagnostics("", sources=first.replace("support:首段|安全前缀", role))
                self.assertIn("invalid support purpose", error)

    def test_wrong_existing_anchor(self):
        errors = self.diagnostics("Heading\n[反例 118](docs/Assumptions.md#pacbf-118)")
        self.assertEqual(len(errors), 1)
        for part in ("README.md:2:", "#pacbf-118", "counterexample 118", "counterexample 119"):
            self.assertIn(part, errors[0])

    def test_missing_anchor(self):
        errors = self.diagnostics("[反例 118](docs/Assumptions.md#missing)")
        self.assertEqual(len(errors), 1)
        self.assertIn("missing Markdown anchor", errors[0])

    def test_nested_case_labels(self):
        for label in ("反例 118 的区间 [0,1]", "反例 118 的区间 [a,b]", "反例 118–120 [I=[0,1]]"):
            with self.subTest(label=label):
                good = f"[{label}](docs/Assumptions.md#first)"
                bad = f"[{label}](docs/Assumptions.md#pacbf-118)"
                errors = self.diagnostics(f"{good} {bad} {good}")
                self.assertEqual(len(errors), 1)
                self.assertIn(f"[{label}] displays counterexample 118, target has counterexample 119",
                              errors[0])

    def test_escaped_and_literal_brackets(self):
        for label in (r"反例 118 的区间 \[0,1\]", r"反例 118 的区间 $(-\infty,0]$",
                      "反例 118 的区间 $[a,b)$", "反例 118 的记号 `]`"):
            with self.subTest(label=label):
                errors = self.diagnostics(f"[{label}](docs/Assumptions.md#pacbf-118)")
                self.assertEqual(len(errors), 1)
                self.assertIn(f"[{label}] displays counterexample 118", errors[0])

    def test_chinese_number_boundaries(self):
        errors = self.diagnostics(
            "[反例一览](docs/Assumptions.md#general) [反例清单](docs/Assumptions.md)\n"
            "[反例 118 和反例一览](docs/Assumptions.md#first)\n"
            "[反例一的区间 [a,b]](docs/Assumptions.md#first)\n"
            "[反例四十一与反例一](docs/Assumptions.md#legacy)")
        self.assertEqual(len(errors), 2)
        self.assertIn("displays counterexample 1, target has counterexample 118", errors[0])
        self.assertIn("displays counterexample 41, target has counterexample 1", errors[1])

    def test_correct_and_legacy(self):
        self.assertEqual(self.diagnostics(
            "[反例一](docs/Assumptions.md#legacy) [反例四十一](docs/Assumptions.md#old)\n"
            "[反例 118](docs/Assumptions.md#first) [反例 118 的限制版本](docs/Assumptions.md#limit)\n"
            "[非零平移负例 119](docs/Assumptions.md#pacbf-118)"), [])

    def test_same_page_navigation(self):
        errors = self.diagnostics("", records=self.records + "[118 辅助罚权](#pacbf-118) [119](#first)")
        self.assertEqual(len(errors), 2)
        for error in errors:
            self.assertIn(f"{CASES}:", error)
        self.assertIn("counterexample 119", errors[0])
        self.assertIn("counterexample 118", errors[1])

    def test_range_and_list(self):
        self.assertEqual(self.diagnostics(
            "[反例 118–120](docs/Assumptions.md#first)\n"
            "[反例 118、119 与反例 120](docs/Assumptions.md#first)\n"
            "[反例一百一十八至一百二十](docs/Assumptions.md#first)"), [])
        errors = self.diagnostics(
            "[反例 118–120](docs/Assumptions.md#end)\n"
            "[反例 118–121](docs/Assumptions.md#first)\n"
            "[反例 120、负例 121](docs/Assumptions.md#end)\n"
            "[反例 119–118](docs/Assumptions.md#pacbf-118)")
        self.assertEqual(len(errors), 4)
        self.assertIn("target has counterexample 120", errors[0])
        self.assertIn("range 118–121", errors[1])
        self.assertIn("unknown counterexample 121", errors[2])
        self.assertIn("range 119–118", errors[3])

    def test_description_and_unregistered_section(self):
        errors = self.diagnostics(
            "[四阶周期解](docs/Assumptions.md#general) [式 (6.13)](docs/Assumptions.md#first)\n"
            "[数学假设与反例清单](docs/Assumptions.md)\n"
            "[反例 118](docs/Assumptions.md#general)\n"
            "[反例 118](docs/Assumptions.md)")
        self.assertEqual(len(errors), 2)
        self.assertTrue(all("no registered counterexample" in e for e in errors))

    def test_bad_registrations(self):
        errors = self.diagnostics("", records=self.records +
                                  "## 反例 118 · 重复\n<a id=\"other\"></a>\n"
                                  "## 反例 999 的限制版本 · 无主登记")
        self.assertEqual(len(errors), 3)
        self.assertIn("missing preceding explicit anchor", errors[0])
        self.assertIn("already registered", errors[1])
        self.assertIn("no primary registration", errors[2])

    def test_hidden_links_ignored(self):
        bad = "[反例 119](docs/Assumptions.md#first)"
        self.assertEqual(self.diagnostics(f"<!-- {bad} -->\n```markdown\n{bad}\n```"), [])


class EvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name)
        # Do not copy Git metadata, build caches or the reference book.
        for directory in ("docs", "scripts", ".github", "ILeanSafeAutonomyCBF",
                          "Examples", "Tests", "integration/Downstream"):
            shutil.copytree(ROOT / directory, cls.root / directory,
                            ignore=shutil.ignore_patterns(".lake", "__pycache__", "*.olean"))
        for file in ("README.md", "CHANGELOG.md", "ILeanSafeAutonomyCBF.lean",
                     "lean-toolchain", "lakefile.toml", "lake-manifest.json", ".gitattributes"):
            shutil.copyfile(ROOT / file, cls.root / file)

    def check(self, expected: int) -> str:
        run = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", "scripts/check_evidence.py"],
            cwd=self.root, capture_output=True, encoding="utf-8",
        )
        self.assertEqual(run.returncode, expected, run.stdout + run.stderr)
        if not expected:
            self.assertIn("Evidence check passed.", run.stdout)
            return run.stdout
        return run.stderr

    def fault(self, changes, *diagnostics, baseline=None):
        originals = {}
        try:
            for doc, change in changes.items():
                path = self.root / "docs" / doc
                original = originals[path] = path.read_bytes()
                modified = change(original.decode("utf-8")).encode("utf-8")
                self.assertNotEqual(original, modified, f"sample no longer matches {doc}")
                path.write_bytes(modified)
            output = self.check(1)
            for detail in diagnostics:
                self.assertIn(detail, output)
        finally:
            for path, original in originals.items():
                path.write_bytes(original)
        restored = self.check(0)
        if baseline is not None:
            self.assertEqual(restored, baseline)
        if "-v" in sys.argv:
            print(f"Detected and restored {', '.join(changes)}:\n" + "\n".join(output.splitlines()[:-1]))
        return output

    def theorem_ref(self, file, name):
        # Keep the fault a valid declaration even if line numbers change.
        path = Path("Tests") / file
        lines = lean_lines(self.root / path)
        at, = (i for i, row in enumerate(lines, 1)
               if re.match(rf"^theorem {name}\b", row.strip()))
        return f"../{path.as_posix()}#L{at}"

    def test_direct_counterexample_faults(self):
        doc = "Chapter7Coverage.md"

        def ref(file, name):
            return self.theorem_ref(Path("Counterexamples") / file, name)

        for n, file, wrong in (
            (146, "VectorTrigger.lean", ref("InterSampleACC.lean", "counterexample151")),
            (149, "EventZeno.lean", ref("EventZeno.lean", "dwell")),
        ):
            with self.subTest(case=n):
                old = f"[反例 {n}]({ref(file, f'counterexample{n}')})"
                new = f"[反例 {n}]({wrong})"
                self.fault({doc: lambda s: s.replace(old, new, 1)}, wrong,
                           f"counterexample {n} expected main", file, f"counterexample{n}")

    def test_case_and_theorem_anchor_controls(self):
        doc = "Chapter7Coverage.md"
        for old, new, detail in (
            ("[反例 151](Assumptions.md#acc-sampling-151)", "[反例 151](Assumptions.md#sign-150)",
             "displays counterexample 151, target has counterexample 150"),
            ("[EVT-192](TheoremIndex.md#evt-192)", "[EVT-192](TheoremIndex.md#evt-191)",
             "ID in [EVT-192] disagrees with #evt-191"),
        ):
            with self.subTest(link=new):
                self.fault({doc: lambda s: s.replace(old, new, 1)}, detail)

    def test_chapter7_supporting_declarations(self):
        # Both wrong targets are real, registered support for the same case.
        def swap(text):
            for label, file, name, other, wrong in (
                ("反例 147 的安全前缀", "RobustHold.lean", "first_hold", "DelayedPlant.lean", "x_one"),
                ("反例 153 的修正族", "HighUniform.lean", "common", "HighUniform.lean", "repaired"),
            ):
                good = f"[{label}]({self.theorem_ref(file, name)})"
                self.assertIn(good, text)
                text = text.replace(good, f"[{label}]({self.theorem_ref(other, wrong)})", 1)
            return text

        self.fault({"Chapter7Coverage.md": swap},
                   "counterexample 147 expected support: Tests/RobustHold.lean first_hold",
                   "counterexample 153 expected support: Tests/HighUniform.lean common")

    def test_counterexample_links_in_coverage(self):
        doc = "Chapter6Coverage.md"
        link = "[反例 118](Assumptions.md#pacbf-118)"
        rows = prose(self.root / "docs" / doc)
        lines = [i for i, row in rows for _ in range(row.count(link))]
        self.assertTrue(lines)
        wrong = link.replace("#pacbf-118", "#pacbf-119")
        detail = "displays counterexample 118, target has counterexample 119"
        output = self.fault({doc: lambda text: text.replace(link, wrong)}, detail)
        self.assertEqual(output.count(detail), len(lines))
        for line in lines:
            self.assertIn(f"{doc}:{line}: Assumptions.md#pacbf-119", output)

    def test_source_backlink_and_double_deletion(self):
        baseline = self.check(0)
        for uid, chapter, section in (("LEARN-038", 5, "replay"), ("LEARN-116", 5, "trap"),
                                      ("FEAS-115", 4, "finite-horizon")):
            index, coverage = "TheoremIndex.md", f"Chapter{chapter}Coverage.md"
            both = drop_links(uid, chapter, section)
            with self.subTest(uid=uid, missing="source"):
                self.fault({index: both[index]}, f"{uid} has no source", coverage, index,
                           baseline=baseline)
            with self.subTest(uid=uid, missing="backlink"):
                self.fault({coverage: both[coverage]}, f"{uid} missing backlink",
                           f"{coverage}#{section}", index, baseline=baseline)
            with self.subTest(uid=uid, missing="both"):
                self.fault(both, CHAPTERS.name if chapter == 5 else HISTORY.name,
                           f"{uid} missing both source", index, "backlink in", coverage,
                           baseline=baseline)

    def test_missing_registration_and_both_links(self):
        changes = drop_links("LEARN-038", 5, "replay")
        changes[CHAPTERS.name] = lambda s: re.sub(r"(?m)^LEARN-038\t5\r?\n", "", s)
        self.fault(changes, "LEARN-038 missing chapter assignment", CHAPTERS.name)

    def test_cross_chapter_missing_only_one_pair(self):
        # A second assignment must not be satisfied by a pair in Chapter 4.
        self.fault({CHAPTERS.name: lambda s: s + "FEAS-115\t5\n"},
                   "FEAS-115 missing both source", "Chapter5Coverage.md")

    def test_chapter4_history_scope(self):
        history = self.root / "history-sample.tsv"
        history.write_text(
            "version\tid\taction\tdeclaration\ttypeHash\treason\n"
            "v0.3.0\tT-001\tadd\tA\t1\told\n"
            "v0.4.0-dev\tT-001\trevise\tA\t2\trevised\n"
            "v0.4.0-dev\tT-002\tadd\tB\t3\tnew\n"
            "v0.4.0\tT-003\tadd\tC\t4\tnew\n"
            "v0.4.0\tT-004\tadd\tD\t5\tnew\n"
            "v0.4.1\tT-002\trename\tE\t3\trenamed\n"
            "v0.4.1\tT-003\tretire\tC\t4\tremoved\n"
            "v0.4.1\tT-005\tadd\tF\t6\tlater\n", encoding="utf-8")
        registry = self.root / "chapters-sample.tsv"
        registry.write_text("id\tchapter\nT-005\t5\n", encoding="utf-8")
        errors = []
        self.assertEqual(expected_chapters(history, registry, errors),
                         {"4": {"T-002", "T-004"}, "5": {"T-005"}})
        self.assertEqual(errors, [])

    def test_mixed_batch_cross_chapter_and_retirement(self):
        sample = self.root / "mixed"
        (sample / "docs").mkdir(parents=True, exist_ok=True)
        history = sample / HISTORY
        history.write_text(
            "version\tid\taction\tdeclaration\ttypeHash\treason\n"
            "v0.2.0\tT-020\tadd\tF\t6\tlegacy\n"
            "v0.3.0\tT-030\tadd\tG\t7\tlegacy\n"
            "v0.5.0-dev\tT-001\tadd\tA\t1\tshared\n"
            "v0.5.0-dev\tT-002\tadd\tB\t2\tother chapter\n"
            "v0.5.0-dev\tT-003\tadd\tC\t3\tretired later\n"
            "v0.5.0-dev\tT-004\tadd\tD\t4\tnew\n"
            "v0.5.0-dev\tT-001\trename\tE\t1\tmove\n"
            "v0.5.0-dev\tT-001\trevise\tE\t5\trevise\n"
            "v0.5.0-dev\tT-003\tretire\tC\t3\tremoved\n", encoding="utf-8")
        registry = sample / CHAPTERS
        registry.write_text("id\tchapter\nT-001\t4\nT-001\t5\nT-002\t4\n"
                            "T-003\t4\nT-003\t5\nT-004\t5\n", encoding="utf-8")
        errors = []
        self.assertEqual(expected_chapters(history, registry, errors),
                         {"4": {"T-001", "T-002"}, "5": {"T-001", "T-004"}})
        # Run the actual coverage comparison too. The retired ID has no links.
        docs = Path("docs")
        index = []
        pages = {docs / INDEX: index}
        for chapter in range(2, 6):
            pages[docs / f"Chapter{chapter}Coverage.md"] = [(1, '<a id="top"></a>')]
        for uid, chapters in (("T-020", [2]), ("T-030", [3]), ("T-001", [4, 5]),
                              ("T-002", [4]), ("T-004", [5])):
            index.append((len(index) + 1, f'<a id="{uid.lower()}"></a>'))
            index.append((len(index) + 1, f"### {uid} · example"))
            for chapter in chapters:
                page = f"Chapter{chapter}Coverage.md"
                if chapter != 2:
                    index.append((len(index) + 1, f"| 来源 | [source]({page}#top) |"))
                rows = pages[docs / page]
                rows.append((len(rows) + 1, f"[{uid}]({INDEX}#{uid.lower()})"))
        check_coverage(pages, errors, root=sample)
        self.assertEqual(errors, [])

    def test_invalid_assignment_rows(self):
        history = self.root / "history-invalid.tsv"
        history.write_text("version\tid\taction\nv0.5.0-dev\tT-001\tadd\n", encoding="utf-8")
        registry = self.root / "chapters-invalid.tsv"
        good = "id\tchapter\nT-001\t5\n"
        for text, diagnostic in (
            ("chapter\tid\n", "expected TSV header"),
            (good + "T-001\t5\n", "duplicate assignment T-001"),
            (good + "UNKNOWN-999\t5\n", "UNKNOWN-999 has no add event"),
            (good + "T-001\t05\n", "expected a theorem ID and a chapter number"),
            ("id\tchapter\n", "T-001 missing chapter assignment"),
        ):
            with self.subTest(diagnostic=diagnostic):
                registry.write_text(text, encoding="utf-8")
                errors = []
                expected_chapters(history, registry, errors)
                self.assertIn(diagnostic, "\n".join(errors))

    def test_wrong_declaration(self):
        # Use a valid nearby declaration. A nonempty-line check would pass.
        def swap(text):
            def target(uid):
                entry = text.split("### " + uid + " · ", 1)[1]
                entry = entry.split("\n### ", 1)[0]
                return re.search(r"FiniteHorizon\.lean#L\d+", entry)[0]
            return text.replace(target("FEAS-115"), target("FEAS-116"), 1)

        self.fault({"TheoremIndex.md": swap}, "FEAS-115", "hasNextSolve_iff_nonempty",
                   "hasNextSolve_tick_iff")

    def test_wrong_import(self):
        # Preserve the total number of direct dependencies.
        def replace_edge(text):
            return re.sub(r"(?m)^(\| `Feasibility/FiniteHorizon` .*?)`SampledData/Schedule`",
                          r"\1`SampledData/PrefixIntegral`", text, count=1)

        self.fault({"Architecture.md": replace_edge}, "Feasibility/FiniteHorizon",
                   "SampledData/Schedule only imported", "SampledData/PrefixIntegral only documented")

    def test_lean_comments_and_fields(self):
        path = self.root / "comment-sample.lean"
        path.write_text('/- outer /- nested -/\ntheorem hidden : True := trivial\n-/\n'
                        'def s := "/-" -- /-\n@[simp] theorem visible : True := trivial\n'
                        '  point : True\n', encoding="utf-8")
        self.assertEqual(len(lean_lines(path)), 6)
        self.assertIsNotNone(check_line(path, 2, "`hidden`", True))
        self.assertIsNone(check_line(path, 5, "`visible`", True))
        self.assertIsNone(check_line(path, 6, "`Box.point`", False))
        self.assertIsNotNone(check_line(path, 6, "`Box.other`", False))
        self.assertIsNotNone(check_line(path, 7, "test", False))


if __name__ == "__main__":
    unittest.main()

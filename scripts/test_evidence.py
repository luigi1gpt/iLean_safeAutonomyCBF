"""Exercise the real evidence checker in an isolated copy of the project."""

import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from check_evidence import CHAPTERS, HISTORY, INDEX, check_coverage, expected_chapters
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

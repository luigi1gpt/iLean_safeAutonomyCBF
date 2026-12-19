"""Exercise the real evidence checker in an isolated copy of the project."""

import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from check_lean_source import check_line, lean_lines

ROOT = Path(__file__).resolve().parents[1]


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
                     "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(ROOT / file, cls.root / file)

    def check(self, expected: int) -> str:
        run = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", "scripts/check_evidence.py"],
            cwd=self.root, capture_output=True, encoding="utf-8",
        )
        self.assertEqual(run.returncode, expected, run.stdout + run.stderr)
        if not expected:
            self.assertIn("Evidence check passed.", run.stdout)
        return run.stderr

    def fault(self, doc, change, *diagnostics):
        path = self.root / "docs" / doc
        original = path.read_bytes()
        modified = change(original.decode("utf-8")).encode("utf-8")
        self.assertNotEqual(original, modified, f"sample no longer matches {doc}")
        try:
            path.write_bytes(modified)
            output = self.check(1)
            for detail in diagnostics:
                self.assertIn(detail, output)
        finally:
            path.write_bytes(original)
        self.check(0)
        if "-v" in sys.argv:
            print(f"Detected and restored {doc}:\n" + "\n".join(output.splitlines()[:-1]))

    def test_missing_backlink(self):
        self.fault("Chapter4Coverage.md",
                   lambda text: text.replace("[FEAS-115](TheoremIndex.md#feas-115)", "FEAS-115", 1),
                   "FEAS-115", "missing backlink", "Chapter4Coverage.md#finite-horizon")

    def test_wrong_declaration(self):
        # Use a valid nearby declaration. A nonempty-line check would pass.
        def swap(text):
            def target(uid):
                entry = text.split("### " + uid + " · ", 1)[1]
                entry = entry.split("\n### ", 1)[0]
                return re.search(r"FiniteHorizon\.lean#L\d+", entry)[0]
            return text.replace(target("FEAS-115"), target("FEAS-116"), 1)

        self.fault("TheoremIndex.md", swap, "FEAS-115", "hasNextSolve_iff_nonempty",
                   "hasNextSolve_tick_iff")

    def test_wrong_import(self):
        # Preserve the total number of direct dependencies.
        def replace_edge(text):
            return re.sub(r"(?m)^(\| `Feasibility/FiniteHorizon` .*?)`SampledData/Schedule`",
                          r"\1`SampledData/PrefixIntegral`", text, count=1)

        self.fault("Architecture.md", replace_edge, "Feasibility/FiniteHorizon",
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

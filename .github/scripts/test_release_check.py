"""Offline release rehearsals. Only workflow files are read from disk."""

import io
import subprocess
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import yaml

import check_release as release

WORKFLOWS = Path(__file__).resolve().parents[1] / "workflows"
REPO = "owner/library"
SHA = "a" * 40
TAG = "v0.2.0"
ENV = dict(GITHUB_EVENT_NAME="workflow_dispatch", GITHUB_REF="refs/heads/master",
           DEFAULT_BRANCH="master", GITHUB_REPOSITORY=REPO, GITHUB_SHA=SHA,
           RELEASE_TAG=TAG, TARGET_SHA=SHA)
BASE = ("version\tid\taction\tdeclaration\ttypeHash\treason\n"
        "v0.1.0\tT-001\tadd\tA\t1\tfirst\n")
HISTORY = BASE + "v0.2.0-dev\tT-002\tadd\tB\t2\tsecond\n"
NOTES = "## 未发布\n\n## v0.2.0 · 2026-12-15\n\nNew proofs.\n\n## v0.1.0 · 2026-01-01\nFirst.\n"


def workflow(filename):
    # BaseLoader preserves the key 'on' instead of treating it as a YAML 1.1 boolean.
    return yaml.load((WORKFLOWS / filename).read_text(encoding="utf-8"), Loader=yaml.BaseLoader)


class ReleaseCheck(unittest.TestCase):
    def setUp(self):
        self.files = {"lakefile.toml": 'version = "0.2.0"', "CHANGELOG.md": NOTES,
                      release.HISTORY: HISTORY}
        self.run_info = dict(id=17, run_number=3, run_attempt=1, path=".github/workflows/lean_action_ci.yml",
                             event="push", head_branch="master", head_sha=SHA,
                             repository={"full_name": REPO}, head_repository={"full_name": REPO},
                             status="completed", conclusion="success")
        self.runs = [self.run_info]
        self.jobs = [dict(name=n, status="completed", conclusion="success", head_sha=SHA)
                     for n in ["build", "release-check-tests"]]
        self.tags = "v0.1.0\n"
        self.tip = SHA
        self.git = self.enterContext(patch.object(release, "git", side_effect=self.read_git))
        self.api = self.enterContext(patch.object(release, "github", side_effect=self.read_api))

    def read_git(self, *args):
        if args[0] == "show" and args[1].startswith(SHA + ":"):
            return self.files[args[1].split(":", 1)[1]]
        return {
            ("rev-parse", "HEAD"): SHA,
            ("rev-parse", "--is-shallow-repository"): "false",
            ("tag", "--list"): self.tags,
            ("merge-base", "--is-ancestor", "refs/tags/v0.1.0", SHA): "",
            ("show", "refs/tags/v0.1.0:docs/TheoremHistory.tsv"): BASE,
        }[args]

    def read_api(self, path):
        return {
            "actions/workflows/lean_action_ci.yml/runs?event=push&branch=master&head_sha="
            + SHA + "&per_page=100": {"workflow_runs": self.runs, "total_count": len(self.runs)},
            "actions/runs/17/jobs?filter=latest&per_page=100": {"jobs": self.jobs},
            "branches/master": {"commit": {"sha": self.tip}},
        }[path]

    def test_toolchain_push_has_no_release_path(self):
        self.assertFalse((WORKFLOWS / "create-release.yml").exists())
        flow = workflow("release-check.yml")
        self.assertEqual(set(flow["on"]), {"workflow_dispatch"})
        self.assertEqual(flow["permissions"], {"actions": "read", "contents": "read"})
        self.assertEqual(set(flow["jobs"]), {"check"})
        job = flow["jobs"]["check"]
        self.assertNotIn("permissions", job)
        checkout, check = job["steps"]
        self.assertEqual(checkout["with"]["persist-credentials"], "false")
        self.assertEqual(checkout["with"]["fetch-depth"], "0")
        self.assertEqual(checkout["with"]["ref"], "${{ github.sha }}")
        self.assertEqual(check["run"], "python3 -B .github/scripts/check_release.py")
        self.assertEqual(check["env"]["TARGET_SHA"], "${{ inputs.commit }}")
        self.assertEqual(check["env"]["RELEASE_TAG"], "${{ inputs.tag }}")
        ci = workflow("lean_action_ci.yml")
        self.assertIn("push", ci["on"])
        self.assertEqual(ci["jobs"]["release-check-tests"]["permissions"], {"contents": "read"})
        self.assertIn("build", ci["jobs"])
        # Even with otherwise valid release inputs, a push must stop before Git or the API.
        with self.assertRaisesRegex(ValueError, "Manual dispatch"):
            release.check(dict(ENV, GITHUB_EVENT_NAME="push"))
        self.git.assert_not_called()
        self.api.assert_not_called()

    def test_no_push_workflow_can_write_repository_contents(self):
        for path in WORKFLOWS.glob("*.y*ml"):
            flow = workflow(path.name)
            if "push" not in flow["on"]:
                continue
            for name, job in flow["jobs"].items():
                with self.subTest(workflow=path.name, job=name):
                    permissions = job.get("permissions", flow.get("permissions"))
                    self.assertIsNotNone(permissions, "Push jobs must not inherit write access")
                    if isinstance(permissions, dict):
                        self.assertIn(permissions.get("contents", "none"), {"none", "read"})
                    else:
                        self.assertEqual(permissions, "read-all")
                    for step in job.get("steps", []):
                        self.assertNotIn("lean-release-tag", step.get("uses", ""))

    def test_unrelated_release_tag_is_rejected(self):
        def unrelated(*args):
            if args[0] == "merge-base":
                raise subprocess.CalledProcessError(1, args)
            return self.read_git(*args)

        self.git.side_effect = unrelated
        with self.assertRaises(subprocess.CalledProcessError):
            release.check(ENV)
        self.api.assert_not_called()

    def test_toolchain_only_change_cannot_be_released_manually(self):
        self.files["lakefile.toml"] = 'version = "0.1.0"'
        self.files["lean-toolchain"] = "leanprover/lean4:v4.99.0"
        self.files[release.HISTORY] = BASE
        self.files["CHANGELOG.md"] = "## v0.1.0 · 2026-01-01\nFirst.\n"
        for tag in ("v0.1.0", "v4.99.0", TAG):
            with self.subTest(tag=tag), self.assertRaises(ValueError):
                release.check(dict(ENV, RELEASE_TAG=tag))
        self.api.assert_not_called()

    def test_candidate_with_development_history_or_no_api_change(self):
        for rows in (HISTORY, HISTORY.replace("-dev", ""), BASE):
            self.files[release.HISTORY] = rows
            with self.subTest(rows=rows), redirect_stdout(io.StringIO()) as output:
                release.check(ENV)
                self.assertIn(f"{TAG} at {SHA}", output.getvalue())

    def test_dispatch_must_pin_default_branch_commit(self):
        for fields in (dict(GITHUB_REF="refs/tags/" + TAG), dict(GITHUB_REF="refs/heads/topic"),
                       dict(TARGET_SHA=SHA[:7]), dict(TARGET_SHA="b" * 40), dict(GITHUB_SHA="b" * 40),
                       dict(TARGET_SHA="b" * 40, GITHUB_SHA="b" * 40)):
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                release.check(dict(ENV, **fields))
        self.api.assert_not_called()

    def test_existing_older_or_invalid_tag(self):
        for tag in ("v0.1.0", "v0.0.9", "v0.2.0-dev", "v0.02.0", "0.2.0", "v0.2.0\n"):
            with self.subTest(tag=tag), self.assertRaises(ValueError):
                release.check(dict(ENV, RELEASE_TAG=tag))
        self.tags += "v0.10.0\n"
        with self.assertRaises(ValueError):
            release.check(ENV)

    def test_invalid_baseline(self):
        self.tags = ""
        with self.assertRaisesRegex(ValueError, "previous"):
            release.check(ENV)
        self.tags = "v0.1.0\n"
        self.git.side_effect = lambda *a: ("true" if "--is-shallow-repository" in a
                                           else self.read_git(*a))
        with self.assertRaisesRegex(ValueError, "Full history"):
            release.check(ENV)

    def test_wrong_version_or_incomplete_changelog(self):
        for notes in (NOTES.replace(TAG, "v0.2.1"), NOTES + NOTES,
                      NOTES.replace("New proofs.", ""), NOTES.replace("12-15", "02-31")):
            self.files["CHANGELOG.md"] = notes
            with self.subTest(notes=notes), self.assertRaises(ValueError):
                release.check(ENV)
        self.files["lakefile.toml"] = 'version = "0.1.0"\n[other]\nversion = "0.2.0"'
        with self.assertRaisesRegex(ValueError, "Lake"):
            release.check(ENV)

    def test_modified_history_or_wrong_development_cycle(self):
        for rows in (HISTORY.replace("first", "edited"), HISTORY.replace(TAG, "v0.3.0"), ""):
            self.files[release.HISTORY] = rows
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                release.check(ENV)

    def test_only_matching_push_run(self):
        for fields in (dict(head_sha="b" * 40), dict(event="pull_request"), dict(head_branch="topic"),
                       dict(path=".github/workflows/other.yml"), dict(head_repository={"full_name": "fork/x"})):
            self.runs = [dict(self.run_info, **fields)]
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                release.check(ENV)
        self.runs = []
        with self.assertRaises(ValueError):
            release.check(ENV)

    def test_older_success_is_not_enough(self):
        for fields in (dict(run_number=4, conclusion="failure"),
                       dict(run_attempt=2, status="in_progress", conclusion=None)):
            self.runs = [self.run_info, dict(self.run_info, **fields)]
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                release.check(ENV)

    def test_skipped_job_or_branch_advance(self):
        self.jobs[0]["conclusion"] = "skipped"
        with self.assertRaisesRegex(ValueError, "jobs"):
            release.check(ENV)
        self.jobs[0]["conclusion"] = "success"
        self.tip = "b" * 40
        with self.assertRaisesRegex(ValueError, "moved"):
            release.check(ENV)


if __name__ == "__main__":
    unittest.main()

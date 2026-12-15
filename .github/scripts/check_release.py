"""Read-only project release preflight. Never create a tag or a release."""

import json
import os
import re
import subprocess
import sys
import tomllib
from datetime import date
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

NUMBER = r"(?:0|[1-9][0-9]*)"
TAG = re.compile(rf"v{NUMBER}\.{NUMBER}\.{NUMBER}")
HISTORY = "docs/TheoremHistory.tsv"
CI = "lean_action_ci.yml"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], encoding="utf-8")


def github(path):
    """Only read the triggering repository, using the workflow's read-only token."""
    url = f"https://api.github.com/repos/{os.environ['GITHUB_REPOSITORY']}/{path}"
    request = Request(url, method="GET", headers={
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "Accept": "application/vnd.github+json",
        "User-Agent": "cbf-release-check",
    })
    with urlopen(request, timeout=30) as response:
        return json.load(response)


def version(tag):
    return tuple(map(int, tag[1:].split(".")))


def check_notes(tag, text):
    # The optional unreleased section precedes the newest dated project version.
    sections = re.split(r"^## +", text, flags=re.MULTILINE)[1:]
    if sections and sections[0].split("\n", 1)[0].strip() == "未发布":
        sections = sections[1:]
    require(sections, "Missing version in CHANGELOG.md")
    heading, _, body = sections[0].partition("\n")
    match = re.fullmatch(re.escape(tag) + r" · ([0-9]{4}-[0-9]{2}-[0-9]{2})", heading.strip())
    require(match and body.strip(), "Expected a dated, nonempty first release section for " + tag)
    date.fromisoformat(match[1])
    require(not any(s.split()[:1] == [tag] for s in sections[1:]), "Duplicate release notes")


def check_history(tag, old, new):
    # Lean CI replays every transition and checks the index. Here, bind the
    # append-only suffix to this release without rewriting development rows.
    before, after = old.splitlines(), new.splitlines()
    require(before and before[0] == "version\tid\taction\tdeclaration\ttypeHash\treason",
            "Missing history baseline")
    require(after[:len(before)] == before, "Published theorem history changed")
    for line in after[len(before):]:
        fields = line.split("\t")
        require(len(fields) == 6 and fields[0] in (tag, tag + "-dev"),
                "Theorem history contains changes for a different version")


def check_commit(tag, sha):
    require(git("rev-parse", "HEAD").strip() == sha, "Checkout differs from the requested SHA")
    require(git("rev-parse", "--is-shallow-repository").strip() == "false", "Full history required")
    tags = [t for t in git("tag", "--list").splitlines() if TAG.fullmatch(t)]
    require(tags, "No previous project release tag found")
    previous = max(tags, key=version)
    require(version(tag) > version(previous), f"Tag must be newer than {previous}")
    base = "refs/tags/" + previous
    git("merge-base", "--is-ancestor", base, sha)
    lake = tomllib.loads(git("show", sha + ":lakefile.toml"))
    require(lake.get("version") == tag[1:], "Tag does not match the Lake project version")
    check_notes(tag, git("show", sha + ":CHANGELOG.md"))
    check_history(tag, git("show", base + ":" + HISTORY), git("show", sha + ":" + HISTORY))
    return previous


def check_ci(repo, branch, sha):
    query = urlencode(dict(event="push", branch=branch, head_sha=sha, per_page=100))
    result = github(f"actions/workflows/{CI}/runs?{query}")
    runs = result["workflow_runs"]
    require(runs and len(runs) == result["total_count"], "Missing or incomplete CI history")
    # Do not filter for success. A pending or failed rerun supersedes an old green result.
    run = max(runs, key=lambda r: (r["run_number"], r["run_attempt"]))
    require(run["path"] == ".github/workflows/" + CI and run["event"] == "push"
            and run["head_branch"] == branch and run["head_sha"] == sha
            and run["repository"]["full_name"] == repo and run["head_repository"]["full_name"] == repo,
            "Unexpected CI source or revision")
    require(run["status"] == "completed" and run["conclusion"] == "success",
            "Latest default-branch push CI has not succeeded")
    jobs = github(f"actions/runs/{run['id']}/jobs?filter=latest&per_page=100")["jobs"]
    passed = {j["name"] for j in jobs if j["head_sha"] == sha and j["status"] == "completed"
              and j["conclusion"] == "success"}
    require({"build", "release-check-tests"} <= passed, "Required CI jobs did not both pass")
    return run["id"]


def check(env):
    require(env["GITHUB_EVENT_NAME"] == "workflow_dispatch", "Manual dispatch required")
    branch = env["DEFAULT_BRANCH"]
    require(env["GITHUB_REF"] == "refs/heads/" + branch, "Select the default branch")
    tag, sha = env["RELEASE_TAG"], env["TARGET_SHA"]
    require(TAG.fullmatch(tag), "Expected a project tag vX.Y.Z")
    require(re.fullmatch("[0-9a-f]{40}", sha) and sha == env["GITHUB_SHA"],
            "Use the full SHA selected by this dispatch")
    previous = check_commit(tag, sha)
    run_id = check_ci(env["GITHUB_REPOSITORY"], branch, sha)
    tip = github("branches/" + quote(branch, safe=""))["commit"]["sha"]
    require(tip == sha, "Default branch moved. Check the new commit separately.")
    print(f"Read-only check passed: {previous} -> {tag} at {sha}, CI run {run_id}.")
    print("No tag or release was created.")


if __name__ == "__main__":
    try:
        check(os.environ)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release check failed: {error}")

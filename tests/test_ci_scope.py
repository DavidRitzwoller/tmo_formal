"""Exercise README-only CI selection against real Git comparisons."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCOPE = Path(__file__).resolve().parents[1] / "scripts" / "ci_scope.py"


class ScopeTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.git("init", "-q")
        self.commit("README.md", "TMO/README.md", "TMO.lean")
        self.base = self.git("rev-parse", "HEAD")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def commit(self, *paths):
        for path in paths:
            file = self.root / path
            file.parent.mkdir(parents=True, exist_ok=True)
            with file.open("a") as stream:
                stream.write("edit\n")
        self.git("add", "-A")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.org",
                 "commit", "--no-gpg-sign", "-qm", "test revision")

    def scope(self, event, base=None):
        env = dict(os.environ, GITHUB_EVENT_NAME=event, BASE_SHA=self.base if base is None else base)
        result = subprocess.run([sys.executable, SCOPE], cwd=self.root, env=env,
                                text=True, capture_output=True, check=True)
        return result.stdout.strip()

    def test_readme_edit(self):
        self.commit("README.md")
        for event in ("pull_request", "push"):
            self.assertEqual(self.scope(event), "readme_only=true")
        self.assertEqual(self.scope("workflow_dispatch"), "readme_only=false")

    def test_whole_push_includes_earlier_lean_changes(self):
        self.commit("TMO.lean")
        self.commit("README.md")
        self.assertEqual(self.scope("push"), "readme_only=false")

    def test_nested_readme(self):
        self.commit("TMO/README.md")
        self.assertEqual(self.scope("pull_request"), "readme_only=false")

    def test_readme_and_workflow_change(self):
        self.commit("README.md", ".github/workflows/ci.yml")
        self.assertEqual(self.scope("pull_request"), "readme_only=false")

    def test_uncertain_or_empty_comparisons(self):
        self.assertEqual(self.scope("push"), "readme_only=false")
        self.commit("README.md")
        for base in ("", "HEAD^", "0" * 40):
            self.assertEqual(self.scope("push", base), "readme_only=false")

    def test_rename_is_not_a_readme_edit(self):
        (self.root / "README.md").rename(self.root / "OTHER.md")
        self.commit()
        self.assertEqual(self.scope("pull_request"), "readme_only=false")

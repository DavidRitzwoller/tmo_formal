"""Regression tests for the result index and dependency pins."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from scripts import check


class ProofIndexTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for file in ["README.md", "registry/results.json", "lake-manifest.json",
                     "lakefile.toml", "lean-toolchain", "TMO.lean", "scripts/Audit.lean"]:
            (self.root / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(check.ROOT / file, self.root / file)
        for directory in ["TMO", "docs", "examples"]:
            shutil.copytree(check.ROOT / directory, self.root / directory)
        self.index = self.root / "registry/results.json"
        self.results = json.loads(self.index.read_text())

    def reject(self, message):
        self.index.write_text(json.dumps(self.results))
        with self.assertRaisesRegex(ValueError, message):
            check.check_results(self.root)

    def test_index_and_pins(self):
        check.check_results(self.root)
        check.check_pins(self.root)
        check.check_modules(self.root)

    def test_result_number(self):
        self.results[2]["number"] = "Theorem 5.1"
        self.reject("misnumbered")

    def test_incomplete_result(self):
        self.results[0].update(status="closed", examples=[])
        self.reject("Incomplete endpoint")

    def test_open_with_endpoint(self):
        self.results[0].update(status="open", theorem="not_a_result")
        self.reject("Unexpected endpoint")

    def test_stale_link(self):
        self.results[0].update(status="closed", theorem="estimate_zero",
                               file="TMO/Estimator.lean", examples=["examples/Estimator.lean"])
        self.reject("proof link")

    def test_duplicate_import(self):
        root = self.root / "TMO.lean"
        root.write_text(root.read_text() + "\npublic import TMO.Estimator\n")
        with self.assertRaisesRegex(ValueError, "Root imports"):
            check.check_modules(self.root)

    def test_changed_dependency(self):
        path = self.root / "lake-manifest.json"
        path.write_text(path.read_text().replace(check.PINS["ELU"], "0" * 40))
        with self.assertRaisesRegex(ValueError, "manifest revision"):
            check.check_pins(self.root)

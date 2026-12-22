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
        for file in ["README.md", "AGENTS.md", "registry/results.json", "lake-manifest.json",
                     "lakefile.toml", "lean-toolchain", "TMO.lean", "scripts/Audit.lean",
                     "scripts/replay.py", ".github/workflows/ci.yml", "CITATION.cff", "LICENSE"]:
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

    def test_source_guide_link(self):
        path = self.root / "TMO/README.md"
        path.write_text(path.read_text() + "\n[Missing component](Shared/Absent)\n")
        self.reject("Broken local link")

    def test_development_guide_link(self):
        (self.root / "AGENTS.md").write_text("[Missing](docs/Missing.md)\n")
        self.reject("Broken local link")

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
                               file="TMO/Model/Estimator.lean", examples=["examples/Estimator.lean"])
        self.reject("proof link")

    def test_duplicate_import(self):
        root = self.root / "TMO.lean"
        root.write_text(root.read_text() + "\npublic import TMO.Model.Estimator\n")
        with self.assertRaisesRegex(ValueError, "Root imports"):
            check.check_modules(self.root)

    def test_shared_component_must_be_independent(self):
        path = self.root / "TMO/Shared/Projection/Projection.lean"
        path.write_text(path.read_text() + "\npublic import TMO.MinimaxOptimality\n")
        with self.assertRaisesRegex(ValueError, "Common module"):
            check.check_modules(self.root)

    def test_example_cannot_import_old_location(self):
        path = self.root / "examples/Estimator.lean"
        path.write_text(path.read_text() + "\nimport TMO.Estimator\n")
        with self.assertRaisesRegex(ValueError, "Missing paper import"):
            check.check_modules(self.root)

    def test_proof_guide_must_point_to_declaration(self):
        path = self.root / "docs/proofs/Reparametrization.md"
        path.write_text(path.read_text().replace("#L", "#line"))
        self.reject("Stale proof guide")

    def test_supporting_files_live_in_subdirectories(self):
        (self.root / "TMO/Extra.lean").write_text("import TMO.Model.Model\n")
        self.reject("top of TMO")

    def test_example_must_be_attached_to_a_result(self):
        (self.root / "examples/New.lean").write_text("import TMO.Model.Model\n")
        self.reject("Unindexed examples")

    def test_proof_input_links_match_pin(self):
        path = self.root / "docs/proofs/Reparametrization.md"
        path.write_text(path.read_text().replace(check.PINS["ELU"], "bad-revision"))
        self.reject("Unpinned ELU")

    def test_reject_orphan_even_if_root_imports_it(self):
        path = self.root / "TMO/Shared/Unused.lean"
        path.write_text("import TMO.Model.Model\n")
        index = self.root / "TMO.lean"
        index.write_text(index.read_text() + "public import TMO.Shared.Unused\n")
        with self.assertRaisesRegex(ValueError, "Outside the seven"):
            check.check_modules(self.root)

    def test_cached_old_path_cannot_enter_replay(self):
        cache = self.root / ".lake/build/lib/lean"
        check.check_replay_modules(self.root, before_build=True)
        with self.assertRaisesRegex(ValueError, "lake clean TMO"):
            check.check_replay_modules(self.root)
        cache.mkdir(parents=True)
        (cache / "TMO.olean").touch()
        for source in (self.root / "TMO").rglob("*.lean"):
            compiled = cache / source.relative_to(self.root).with_suffix(".olean")
            compiled.parent.mkdir(exist_ok=True, parents=True)
            compiled.touch()
        check.check_replay_modules(self.root)
        (cache / "TMO/Estimator.olean").touch()
        with self.assertRaisesRegex(ValueError, "lake clean TMO"):
            check.check_replay_modules(self.root, before_build=True)
        with self.assertRaisesRegex(ValueError, "lake clean TMO"):
            check.check_replay_modules(self.root)

    def test_changed_dependency(self):
        path = self.root / "lake-manifest.json"
        path.write_text(path.read_text().replace(check.PINS["ELU"], "0" * 40))
        with self.assertRaisesRegex(ValueError, "manifest revision"):
            check.check_pins(self.root)

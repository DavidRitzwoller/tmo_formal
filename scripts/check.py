#!/usr/bin/env python3
"""Validate the public proof index and run Lean verification."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
PINS = {
    "ELU": "0703e8007fc4b5f3997ac484c9e401877b20495c",
    "mathlib": "b19a33db3379b26e9dd8e640ee93c4f0548fca0a",
}


def run(*args: str, cwd: Path = None, env_updates: dict = None,
        reject_lean_warnings: bool = False) -> None:
    print("+ " + " ".join(args), flush=True)
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "1")
    env.update(env_updates or {})
    if not reject_lean_warnings:
        subprocess.run(args, cwd=cwd or ROOT, env=env, check=True)
        return
    completed = subprocess.run(args, cwd=cwd or ROOT, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(completed.stdout, end="", flush=True)
    completed.check_returncode()
    for line in completed.stdout.splitlines():
        try:
            diagnostic = json.loads(line)
        except ValueError:
            continue
        if isinstance(diagnostic, dict) and diagnostic.get("severity") in {"warning", "error"}:
            raise RuntimeError("Lean emitted a warning or error diagnostic during direct compilation")


def check_pins(root):
    config = tomllib.loads((root / "lakefile.toml").read_text())
    manifest = json.loads((root / "lake-manifest.json").read_text())
    if config["name"] != "TMO" or config["version"] != "0.0.1":
        raise ValueError("Unexpected library name or version")
    if (root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.37.0":
        raise ValueError("Unexpected Lean toolchain")
    requirements = {r["name"]: r["rev"] for r in config["require"]}
    if requirements != PINS or len(config["require"]) != len(PINS):
        raise ValueError("Check the ELU and Mathlib pins")
    for name, ref in PINS.items():
        matches = [r for r in manifest["packages"] if r["name"] == name]
        if len(matches) != 1 or matches[0]["type"] != "git" or matches[0]["rev"] != ref:
            raise ValueError(f"Unexpected manifest revision for {name}")


def check_modules(root):
    files = sorted((root / "TMO").rglob("*.lean"))
    modules = {".".join(p.relative_to(root).with_suffix("").parts) for p in files}
    imports = re.findall(r"^public import (TMO\.[\w.]+)$",
                         (root / "TMO.lean").read_text(), re.M)
    if not modules or len(imports) != len(modules) or set(imports) != modules:
        raise ValueError("Root imports must cover each library module exactly once")
    graph = {}
    # A stale build cache can otherwise hide a reference to a pre-move module.
    for path in [*files, *(root / "examples").rglob("*.lean")]:
        area = path.relative_to(root).parts[:2]
        dependencies = re.findall(r"^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?"
                               r"(TMO(?:\.[\w.]+)?)\b", path.read_text(), re.M)
        if area[0] == "TMO":
            graph[".".join(path.relative_to(root).with_suffix("").parts)] = set(dependencies)
        for name in dependencies:
            if name != "TMO" and name not in modules:
                raise ValueError(f"Missing paper import {name} in {path}")
            if area in {("TMO", "Model"), ("TMO", "Shared")} and not name.startswith(
                    ("TMO.Model.", "TMO.Shared.")):
                raise ValueError(f"Common module imports a proof component {name} in {path}")
            if area == ("TMO", "Model") and not name.startswith("TMO.Model."):
                raise ValueError(f"Model depends on a derived result {name} in {path}")
    # The root imports every file. Check reachability from the results alone.
    pending = [m for m in modules if m.count(".") == 1]
    visited = set()
    while pending:
        name = pending.pop()
        if name not in visited:
            visited.add(name)
            pending.extend(graph.get(name, set()))
    if modules - visited:
        raise ValueError(f"Outside the seven proof dependency trees: {sorted(modules - visited)}")
    return len(files)


def check_results(root):
    results = json.loads((root / "registry/results.json").read_text())
    labels = ["Lemma 4.1", "Lemma 4.2", "Lemma 4.3", "Theorem 4.1",
              "Theorem 4.2", "Theorem 5.1", "Theorem 5.2"]
    if [item["number"] for item in results] != labels:
        raise ValueError("Missing or misnumbered result")
    names = [item["theorem"] for item in results if item["theorem"]]
    if len(set(names)) != len(names):
        raise ValueError("Duplicate theorem")
    readme = (root / "README.md").read_text()
    documented = set()
    for item in results:
        path = item["file"]
        name = item["theorem"]
        number = item["number"]
        if item["status"] == "open":
            if path or name or item["examples"] or f'| {number} | {item["title"]} | Open |' not in readme:
                raise ValueError(f"Unexpected endpoint or status for {number}")
            continue
        if item["status"] != "closed" or not item["examples"] or not path or not name:
            raise ValueError(f"Incomplete endpoint for {number}")
        if not re.fullmatch(r"TMO/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+[.]lean", path):
            raise ValueError("Invalid result file")
        matches = [i for i, line in enumerate((root / path).read_text().splitlines(), 1)
                   if re.match(r"^theorem " + re.escape(name) + r"\b", line)]
        if len(matches) != 1 or f"[{number}]({path}#L{matches[0]})" not in readme:
            raise ValueError(f"Broken proof link for {number} ({name})")
        guide = f"docs/proofs/{Path(path).stem}.md"
        if not (root / guide).is_file() or f"]({guide})" not in readme:
            raise ValueError(f"Missing proof guide for {number}")
        text = (root / guide).read_text()
        if f"](../../{path}#L{matches[0]})" not in text or item["source"] not in text:
            raise ValueError(f"Stale proof guide for {number}")
        for link in re.findall(r"\]\(https://github\.com/DavidRitzwoller/"
                               r"EconometricsLeanUtilities/blob/([^/)]+)/", text):
            if link != PINS["ELU"]:
                raise ValueError(f"Unpinned ELU reference for {number}")
        for example in item["examples"]:
            if not (root / example).is_file():
                raise ValueError(f"Missing example for {number}")
            if f"](../../{example})" not in text:
                raise ValueError(f"Missing guide example for {number}: {example}")
            documented.add(example)
    available = {str(p.relative_to(root)) for p in (root / "examples").rglob("*.lean")}
    if documented != available:
        raise ValueError(f"Unindexed examples: {sorted(available - documented)}")
    public = {str(p.relative_to(root)) for p in (root / "TMO").glob("*.lean")}
    if public != {item["file"] for item in results if item["status"] == "closed"}:
        raise ValueError("Keep only the registered results at the top of TMO")
    for doc in [*root.glob("*.md"), *root.glob("docs/**/*.md"), *root.glob("TMO/**/*.md")]:
        for target in re.findall(r"\]\((?!https?://)([^)#]+)", doc.read_text()):
            resolved = (doc.parent / target).resolve()
            if not resolved.is_relative_to(root.resolve()) or not resolved.exists():
                raise ValueError(f"Broken local link in {doc.name} to {target}")


def check_library_references(root, elu):
    """Check the installed dependency, including links that refer to a retired result."""
    registry = json.loads((elu / "registry/results.json").read_text())
    modules = {item["lean_file"][:-5].replace("/", ".") for item in registry["modules"]}
    cards = {item["result_card"] for item in registry["results"]}
    for area in ["TMO", "examples"]:
        for path in (root / area).rglob("*.lean"):
            for name in re.findall(r"^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?"
                                   r"(ELU\.[\w.]+)\b", path.read_text(), re.M):
                if name not in modules:
                    raise ValueError(f"Missing ELU import {name} in {path}")
    for path in (root / "docs/proofs").glob("*.md"):
        for card in re.findall(r"/(docs/results/[^)#\s]+)", path.read_text()):
            if card not in cards:
                raise ValueError(f"Inactive ELU result in {path.name}: {card}")


def check_replay_modules(root, *, before_build=False):
    """LeanChecker enumerates every compiled module with the specified prefix."""
    expected = {p.relative_to(root).with_suffix(".olean") for p in (root / "TMO").rglob("*.lean")}
    cache = root / ".lake/build/lib/lean"
    actual = {p.relative_to(cache) for p in (cache / "TMO").rglob("*.olean")}
    if before_build and actual <= expected:
        return
    if expected != actual or not (cache / "TMO.olean").is_file():
        raise ValueError("TMO build products differ from source modules. "
                         "Use `lake clean TMO` and rebuild before replay.")


def inventory():
    check_pins(ROOT)
    count = check_modules(ROOT)
    check_results(ROOT)
    print(f"PASS: {count} modules, seven result entries and pinned dependencies.", flush=True)


def acceptance(*, integration: bool) -> None:
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    run(sys.executable, "-m", "unittest", "discover", "-s", "tests")
    inventory()
    check_replay_modules(ROOT, before_build=True)
    run(lake, "build", "--wfail")
    # The installed dependency is pinned independently of any neighboring checkout.
    elu = ROOT / ".lake/packages/ELU"
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=elu, text=True).strip() != PINS["ELU"]:
        raise RuntimeError("Unexpected ELU checkout")
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=elu):
        raise RuntimeError("ELU has local edits")
    check_replay_modules(ROOT)
    check_library_references(ROOT, elu)
    if not integration:
        # Run the standalone ELU suite against the shared dependency cache.
        packages = elu / ".lake/packages"
        if not packages.exists():
            packages.parent.mkdir(parents=True, exist_ok=True)
            packages.symlink_to(ROOT / ".lake/packages", target_is_directory=True)
        run(sys.executable, "scripts/check.py", cwd=elu)
    for path in [ROOT / "scripts/Audit.lean",
                 *sorted((ROOT / "examples").rglob("*.lean"))]:
        run(lake, "env", "lean", "--json", "-DwarningAsError=true",
            str(path.relative_to(ROOT)), reject_lean_warnings=True)
    run(lake, "env", sys.executable, "scripts/replay.py", "TMO")
    pending = [entry["number"] for entry in json.loads((ROOT / "registry/results.json").read_text())
               if entry["status"] != "closed"]
    if pending:
        raise RuntimeError(f"Open results prevent acceptance: {pending}")
    print("PASS: TMO axiom audit, examples and kernel replay.", flush=True)


if __name__ == "__main__":
    from workflow import cli
    cli(ROOT, "TMO", run, acceptance, inventory)

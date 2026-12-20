"""Small command interface shared by the two independent Lean checkouts."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()


def development(root, library, targets, run):
    """Build named modules and the project imports of explicitly selected examples."""
    if not targets:
        raise SystemExit("Specify a module or example, e.g. " + library + ".Algebra.FWL")
    modules, examples = set(), []
    for target in targets:
        path = Path(target)
        if path.suffix == ".lean":
            if path.is_absolute() or ".." in path.parts or not (root / path).is_file():
                raise SystemExit(f"Expected an existing relative Lean path: {target}")
            if path.parts[0] == "examples":
                examples.append(str(path))
                for name in re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.]+)",
                                       (root / path).read_text()):
                    if name.split(".")[0] in (library, "ELU"):
                        modules.add(name)
                continue
            target = ".".join(path.with_suffix("").parts)
        if (not re.fullmatch(library + r"(?:\.[A-Za-z_]\w*)*", target)
                or not (root / (target.replace(".", "/") + ".lean")).is_file()):
            raise SystemExit(f"Unknown {library} module: {target}")
        modules.add(target)
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    if modules:
        run(lake, "build", "--wfail", *sorted(modules))
    for example in dict.fromkeys(examples):
        run(lake, "env", "lean", "--json", "-DwarningAsError=true", example,
            reject_lean_warnings=True)
    print("PASS: selected development targets only. No complete proof or dependency audit.")


def release(root):
    """Capture the full, uncached command's output. Never create a tag or publish."""
    if git(root, "status", "--porcelain"):
        raise SystemExit("Release evidence requires a clean checkout.")
    revision = git(root, "rev-parse", "HEAD")
    report = root / ".lake" / f"verification-{revision}.txt"
    report.parent.mkdir(exist_ok=True)
    result = subprocess.run([sys.executable, "scripts/check.py"], cwd=root, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    if git(root, "rev-parse", "HEAD") != revision or git(root, "status", "--porcelain"):
        raise SystemExit("Source changed during verification. No report written.")
    digest = hashlib.sha256((root / "lake-manifest.json").read_bytes()).hexdigest()
    toolchain = (root / "lean-toolchain").read_text().strip()
    report.write_text(f"{revision}\n{toolchain}\nManifest SHA256 {digest}\n"
                      "python3 scripts/check.py\n" + result.stdout)
    print("Local release verification report:", report)


def cli(root, library, run, acceptance, inventory=None):
    parser = argparse.ArgumentParser(description="Check selected work or run full verification.")
    parser.add_argument("mode", nargs="?", choices=("dev", "integration", "release"),
                        help="default: complete acceptance without publishing or writing a report")
    parser.add_argument("targets", nargs="*", help="dev only: module names or relative Lean paths")
    if inventory:
        parser.add_argument("--inventory-only", action="store_true")
    options = parser.parse_args()
    if inventory and options.inventory_only:
        if options.mode:
            parser.error("--inventory-only cannot be combined with a mode")
        return inventory()
    if options.mode == "dev":
        return development(root, library, options.targets, run)
    if options.targets:
        parser.error("Only dev accepts targets")
    if any((root / f).exists() for f in [".lake/package-overrides.json", "lake-manifest.overrides.json"]):
        parser.error("Lake overrides are allowed only for development")
    if options.mode == "release":
        return release(root)
    acceptance(integration=options.mode == "integration")

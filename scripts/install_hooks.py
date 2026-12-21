"""Install local guards that also work when main lacks the new workflow files."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
HEADER = "#!/bin/sh\n# Formal workspace guard\n"
HOOKS = {
    "pre-commit": '''if [ "$(git symbolic-ref -q HEAD)" = refs/heads/main ]; then
    echo "Commit on the existing development branch. Integrate main by authorized PR." >&2
    exit 1
fi
''',
    "pre-push": '''while read -r local_name local_sha remote_name remote_sha; do
    case "$remote_name" in
        refs/heads/main)
            echo "Direct main push blocked. Use an authorized pull request." >&2
            exit 1 ;;
        refs/tags/v*)
            if [ "${FORMAL_RELEASE_TAG:-}" != "${remote_name#refs/tags/}" ]; then
                echo "Version tag push blocked. Explicit release authorization is required." >&2
                exit 1
            fi ;;
    esac
done
'''
}


def install():
    def git(*args):
        return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()

    if subprocess.run(["git", "config", "--get", "core.hooksPath"], cwd=ROOT,
                      stdout=subprocess.DEVNULL).returncode != 1:
        raise SystemExit("Custom Git hooks path configured. Preserve the existing hook setup.")
    folder = ROOT / git("rev-parse", "--git-path", "hooks")
    folder.mkdir(parents=True, exist_ok=True)
    for name in HOOKS:
        path = folder / name
        if path.is_symlink() or (path.exists() and not path.read_text().startswith(HEADER)):
            raise SystemExit(f"Existing hook left untouched: {path}")
    for name, script in HOOKS.items():
        path = folder / name
        path.write_text(HEADER + script)
        path.chmod(0o755)
    print("Local branch and release guards installed in", folder.resolve())


if __name__ == "__main__":
    install()

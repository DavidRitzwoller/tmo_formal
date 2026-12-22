"""Select the inventory check only for an edit to the root README."""

import os
import re
import subprocess


def readme_only(event, base):
    if event not in ("pull_request", "push") or not re.fullmatch(r"[0-9a-f]{40}", base):
        return False
    # HEAD is the checked-out merge candidate or the new tip of main.
    # Exact NUL-delimited output excludes renames, deletions and extra paths.
    diff = subprocess.run(
        ["git", "diff", "--no-renames", "--ignore-submodules=none", "--name-status",
         "-z", base, "HEAD", "--"],
        stdout=subprocess.PIPE,
    )
    return diff.returncode == 0 and diff.stdout == b"M\0README.md\0"


if __name__ == "__main__":
    only = readme_only(os.environ["GITHUB_EVENT_NAME"], os.environ.get("BASE_SHA", ""))
    print(f"readme_only={str(only).lower()}")

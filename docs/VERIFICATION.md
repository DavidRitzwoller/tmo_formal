# Verification

Local builds use Python 3.11 or newer and Lean 4.37.0. Lake fetches ELU over HTTPS. The [Lake configuration](../lakefile.toml) and [manifest](../lake-manifest.json) pin the dependencies.

| Task | Command |
|---|---|
| Install hooks in a new checkout | `python3 scripts/install_hooks.py` |
| Check the index, imports, pins and proof links | `python3 scripts/check.py --inventory-only` |
| Build selected modules and examples | `python3 scripts/check.py dev TMO.Model.Estimator examples/Estimator.lean` |
| Test the checkers | `python3 -m unittest discover -s tests` |
| Verify TMO | `python3 scripts/check.py integration` |
| Verify TMO and the pinned ELU | `python3 scripts/check.py` |
| Record release evidence for both packages | `python3 scripts/check.py release` |

Use focused checks during development. When changing the ELU pin, inspect the manifest diff and check affected imports, [proof links](DEPENDENCIES.md) and examples.

## Pull requests and releases

[CI](../.github/workflows/ci.yml) runs `verify` on the current PR merge candidate and again on each push to `main`. Require a passing check before merging.

When the only change is an edit to the root `README.md`, `verify` runs `python3 scripts/check.py --inventory-only` without installing Lean. CI compares the merge candidate with the PR base, or the complete push with the previous tip of `main`. Any other change, an empty diff or an unavailable comparison triggers full integration. Manual runs always use the requested integration or release check.

Integration checks the registry, builds TMO and all examples, verifies the installed ELU commit and runs the [compiled audit](../scripts/Audit.lean) and [kernel replay](../scripts/replay.py). All seven results must be closed. The audit checks defining modules and permits only `propext`, `Classical.choice` and `Quot.sound` transitively. Replay covers TMO relative to its imports. Retain separate evidence for ELU, manuscript correspondence and human review.

For an authorized release, run the release check on the exact clean commit and retain `.lake/verification-<commit>.txt`.

## Replay failures

After a module move, use `lake clean TMO` only if obsolete build products remain. Rebuild the affected targets. To diagnose one module, run `lake env leanchecker TMO.Model.Estimator` with its module name.

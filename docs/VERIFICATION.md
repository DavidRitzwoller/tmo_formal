# Verification

Use Python 3.11 or newer, Lean 4.37.0 and SSH access to ELU for local builds. The [Lake configuration](../lakefile.toml) and [manifest](../lake-manifest.json) identify the exact dependencies. Install the local hooks with `python3 scripts/install_hooks.py`.

## Development

Run `python3 scripts/check.py --inventory-only` for the index and pins. It checks that the seven main modules match the registry, that imports refer to current source files and that the model and common constructions do not depend on a proof component. It also checks local links, including the links to theorem declarations in the [proof guides](DEPENDENCIES.md).

Use `python3 scripts/check.py dev TMO.Model.Estimator examples/Estimator.lean` for a focused build. Substitute the modules and examples affected by the change. When changing an ELU pin, inspect the manifest diff and check affected imports, proof links and examples. For checker changes run `python3 -m unittest discover -s tests` and test the changed behavior on a small target.

These checks suffice for routine commits and development pushes. Record what passed and reuse the evidence if the relevant sources, dependencies, toolchain and check scripts are unchanged. Revisit correspondence for claims affected by changes to the statements, assumptions or definitions.

## Integration and release

The [CI workflow](../.github/workflows/ci.yml) runs `python3 scripts/check.py integration` on the proposed merge into `main`. Require a passing `verify` check on the up-to-date candidate before merging. A new candidate supersedes the previous run for that PR. After an authorized merge, CI checks the actual commit pushed to `main` again. Review both results. Skip duplicate local runs.

CI fetches the exact ELU commit in the manifest. Public ELU access needs no additional credential. While ELU is private, a trusted branch in this repository needs a read-only ELU deploy key stored as the Actions secret `ELU_READ_KEY`. The checkout step uses the key only for fetching ELU. Forks receive no key. A failed checkout blocks verification.

Integration runs the validator tests, checks the inventory, builds the paper, verifies the installed ELU revision and proof links, audits declarations, compiles all examples and replays TMO. Any open entry prevents acceptance. Keep the separate ELU verification record for the exact pinned revision.

The [compiled audit](../scripts/Audit.lean) checks registered theorem names and defining modules. It checks transitive axioms of project and imported ELU declarations against `propext`, `Classical.choice` and `Quot.sound`. The bundled leanchecker replays TMO relative to imports. ELU requires its own replay. Mathematical correspondence and independent human review are separate.

Reserve local full checks for an explicit request or a verification problem that focused checks cannot resolve. Plain `python3 scripts/check.py` also runs the entire pinned ELU suite. For a separately authorized release, run `python3 scripts/check.py release` on the exact clean commit and retain `.lake/verification-<commit>.txt`. This runs both suites and publishes nothing.

## Diagnosing replay failures

Integration checks for obsolete compiled modules before building and verifies the complete list after building. If stale files remain after a move, `lake clean TMO` clears the paper package's generated output. Rebuild the affected targets. The [replay runner](../scripts/replay.py) stops LeanChecker after an explicit failure and returns a failed check. Diagnose the affected module with a command such as `lake env leanchecker TMO.Model.Estimator`. A focused retry leaves full acceptance pending.

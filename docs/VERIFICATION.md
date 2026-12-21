# Verification

Use Python 3.11 or newer, Lean 4.37.0 and SSH access to the private ELU repository. The [Lake configuration](../lakefile.toml) and [manifest](../lake-manifest.json) identify the exact dependencies. The local hooks are installed with `python3 scripts/install_hooks.py`.

Run `python3 scripts/check.py --inventory-only` for the index and pins. It checks that the seven main modules match the registry, that imports refer to current source files and that the model and common constructions do not depend on a proof component. It also checks local links, including the links to theorem declarations in the [proof guides](DEPENDENCIES.md).

Use `python3 scripts/check.py dev TMO.Model.Estimator examples/Estimator.lean` for a focused build. Run `python3 scripts/check.py integration` for the full paper check. Any open entry prevents acceptance. A plain invocation also runs the ELU suite.

The [compiled audit](../scripts/Audit.lean) checks registered theorem names and defining modules. It checks transitive axioms of project and imported ELU declarations against `propext`, `Classical.choice` and `Quot.sound`. The bundled leanchecker replays TMO relative to imports. ELU requires its own replay. Mathematical correspondence and independent human review are separate.

Use a fresh package build after moving files. LeanChecker looks for compiled modules throughout its search path. If a checkout contains artifacts for obsolete TMO module names, `lake clean TMO` clears the paper package's build products. Rebuild before replay. The checks on the ELU input links use the same exact revision as Lake.

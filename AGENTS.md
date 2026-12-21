# TMO development

Use the existing `codex/tmo` branch. Inspect the working tree and local and remote branches before editing. Preserve unrelated work. Never commit or push to main. New branches, merges, tags, releases, dependency upgrades, access changes and external messages require explicit owner instruction. Use `python3 scripts/install_hooks.py` in a fresh development checkout. Preserve custom hooks.

The source is *Using Multiple Outcomes to Adjust Standard Errors for Spatial Correlation*, Sections 4 and 5. Follow the seven statements, using the simplified mean estimator including diagonal screening. Keep the manuscript, references in PDF, private paths and work logs outside Git. Read the result and verification guides in docs. Record exact assumptions and distinguish open mathematical inputs from proved conclusions. Pause for owner review of material discrepancies affecting the seven statements or their proofs.

Keep reusable mathematics in ELU. Pin ELU to an exact pushed revision, refresh with `lake update ELU`, inspect the manifest and check affected consumers. Keep the Lean and Mathlib pins. Maintain the index, documentation, proof links and examples together.

Start with [the proof map](docs/DEPENDENCIES.md). Keep the seven registered statements at the top of `TMO/`. Put the experiment and its parameters in `Model/` and common paper constructions in `Shared/`. Neither directory may import a proof component. Put other arguments with the first proof that needs them. Give a substantial argument a directory when that helps a reader follow the proof. Avoid adding a directory solely to hold a couple of short files. Keep the result guide in `docs/proofs/` current when moving a calculation or changing an import.

Use one agent and focused checks during development. Run `python3 scripts/check.py dev` with affected modules and examples, then `python3 scripts/check.py integration` for integration. Maintain complete proofs with no custom axioms or experimental imports. Require a compiled axiom audit and kernel replay. Distinguish machine verification, statement correspondence and independent human review. Commit coherent changes and push substantive verified checkpoints to the designated branch.

Use the [migration guide](docs/MIGRATION.md) to locate earlier imports. Keep the matching experiment, screening thresholds, covariance cases and tuned finite-sample comparisons in this project. Put independent inputs such as a projection identity or a general Gaussian comparison in ELU. When updating the pin also refresh the ELU links in the seven proof guides.

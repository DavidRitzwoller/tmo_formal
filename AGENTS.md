# TMO development

Use the existing `codex/tmo` branch. Inspect the working tree and local and remote branches before editing. Preserve unrelated work. Never commit or push to main. New branches, merges, tags, releases, dependency upgrades, access changes and external messages require explicit owner instruction. Use `python3 scripts/install_hooks.py` in a fresh development checkout. Preserve custom hooks.

The source is *Using Multiple Outcomes to Adjust Standard Errors for Spatial Correlation*, Sections 4 and 5. Follow the seven statements, using the simplified mean estimator including diagonal screening. Keep the manuscript, references in PDF, private paths and work logs outside Git. Read the result and verification guides in docs. Record exact assumptions and distinguish open mathematical inputs from proved conclusions. Pause for owner review of material discrepancies affecting the seven statements or their proofs.

Keep reusable mathematics in ELU. Pin ELU to an exact pushed revision, refresh with `lake update ELU`, inspect the manifest and check affected consumers. Keep the Lean and Mathlib pins. Maintain the index, documentation, proof links and examples together.

Start with [the proof map](docs/DEPENDENCIES.md). Keep the seven registered statements at the top of `TMO/`. Put the experiment and its parameters in `Model/` and common paper constructions in `Shared/`. Neither directory may import a proof component. Put other arguments with the first proof that needs them. Give a substantial argument a directory when that helps a reader follow the proof. Avoid adding a directory solely to hold a couple of short files. Keep the result guide in `docs/proofs/` current when moving a calculation or changing an import.

Use one agent and [focused checks](docs/VERIFICATION.md) during development. Run `python3 scripts/check.py dev` with affected modules and examples. Use `python3 scripts/check.py --inventory-only` for documentation, indexes, pins and paths. Run the relevant tests when editing checkers. Commit coherent changes and push substantive checkpoints to the designated branch. Reuse passing checks on unchanged inputs.

CI runs integration on the current PR merge candidate and again on each push to `main`. Reserve local full checks for explicit requests, unresolved verification problems or an authorized release. The plain command also runs the entire pinned ELU suite. Keep separate evidence for that exact dependency. Maintain complete proofs with no custom axioms or experimental imports. Require a compiled axiom audit and kernel replay at integration. Distinguish machine verification, statement correspondence and independent human review.

Keep the matching experiment, screening thresholds, covariance cases and tuned finite-sample comparisons in this project. Put independent inputs such as a projection identity or a general Gaussian comparison in ELU. When updating the pin also refresh the ELU links in the seven proof guides.

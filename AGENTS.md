# TMO development

Use the existing `codex/tmo` branch. Inspect the working tree and local and remote branches before editing. Preserve unrelated work. Never commit or push to main. New branches, merges, tags, releases, dependency upgrades, access changes and external messages require explicit owner instruction. Use `python3 scripts/install_hooks.py` in a fresh development checkout. Preserve custom hooks.

The source is *Using Multiple Outcomes to Adjust Standard Errors for Spatial Correlation*, Sections 4 and 5. Follow the seven statements, using the simplified mean estimator including diagonal screening. Keep the manuscript, references in PDF, private paths and work logs outside Git. Read the result and verification guides in docs. Record exact assumptions and distinguish open mathematical inputs from proved conclusions. Pause for owner review of material discrepancies affecting the seven statements or their proofs.

Keep reusable mathematics in ELU. Pin ELU to an exact pushed revision, refresh with `lake update ELU`, inspect the manifest and check affected consumers. Keep the Lean and Mathlib pins. Maintain the index, documentation, proof links and examples together.

Use one agent and focused checks during development. Run `python3 scripts/check.py dev` with affected modules and examples, then `python3 scripts/check.py integration` for integration. Maintain complete proofs with no custom axioms or experimental imports. Require a compiled axiom audit and kernel replay. Distinguish machine verification, statement correspondence and independent human review. Commit coherent changes and push substantive verified checkpoints to the designated branch.

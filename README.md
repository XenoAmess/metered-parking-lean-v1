# Simultaneous Comparisons for Metered Parking Functions

Jin Xu · [Preprint 1.0](https://doi.org/10.5281/zenodo.25626824) · [Guide to the proofs](PROOFS.md)

For each word and each integer meter we use the same preference sequence. Different cars always have the same lifetime within one run. The two main comparisons are `MainResults.separated` and `MainResults.nearby`. The latter includes matching bounds for each direction of change. The sign of their difference for general adjacent meters is open.

## Checking the development

Use the pinned toolchain and dependencies. Run `lake exe cache get`, then `lake build Solution Challenge`. Solution imports the 46 original article modules, byte for byte as distributed with the preprint. For 142 targets the comparator uses the original theorem names. Four targets have the prefix `verified_` on the final component. Each is a direct application of the original theorem, replacing arithmetic tactics in finite index proofs with public terms so that the statement has no dependency on module-private helpers. See `Solution.lean` for all four applications. Challenge has its own definitions and statements, imports Mathlib only and uses the statement placeholders required for comparison. The actual proofs in the Solution dependency graph have no placeholders. The workflow runs the official full mechanical preflight. This repository makes no claim of registration or editorial review.

The statement file retains all public definition bodies and theorem headers in dependency order, with the four adjustments to index proofs described above. To match Lean’s separate-module names for cached proofs about numeric literals, it spells out five auxiliary proofs of `Nat.AtLeastTwo` at the affected definitions. They use the standard library instance. The placement of declarations in a single file can cause warnings about generated names. It does not change any proof in the original modules.

## Scope and attribution

Sites and arrival indices start at zero. The cut after b sites separates preferences below b from preferences at least b. `Shield.common`, `Shield.possible` and `Shield.total` count the intersection, union and safe words. `Markers.gap m n q s` counts words that succeed at s and fail at q. The event `Locality.changes` includes a change followed by a return. The comparison covers the mathematical results proved in this article and their supporting lemmas. It does not assert the open conjecture or reverify outside literature.

See the preprint for attribution to Daugherty, Harris, Klein and McClinton, Liu, the public FlareZ123/sniper working notes (in particular the containment and cut arguments), and Dubhashi and Ranjan. The development uses original Lean proofs and Mathlib. OpenAI Codex assisted with research, proofs, text and verification. Original code and this guide are released under the MIT license.

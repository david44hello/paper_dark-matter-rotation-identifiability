<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Dark-Matter Rotation Identifiability & Minimax Theorems (Lean 4.35.0)

Standalone, zero-custom-definition pure-Mathlib `v4.35.0` formalization of the five unconditional analytical pillars of *Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy* ([Concept DOI `10.5281/zenodo.25181465`](https://doi.org/10.5281/zenodo.25181465)).

## Quick Verification

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen statements, proof modules, claim map, axiom probe, and comparator config).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional `sorry` in `RegistryChallenge.lean`).
3. `lake build DarkMatterRotation RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean` confirming all 11 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

## Independent Kernel Replay

To replay compiled `.olean` modules through native `leanchecker` and full-export checkers:

```bash
bash scripts/kernel_replay.sh
```

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `DarkMatterRotationTarget.dark_matter_rotation_core_theorems` (sole intentional `sorry`).
- `RegistrySolution.lean` — Complete proof of `DarkMatterRotationTarget.dark_matter_rotation_core_theorems` from `DarkMatterRotation`.
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `DarkMatterRotation/` — Unconditional pure-Mathlib library (`Core.lean`, `ModelAndMoments.lean`, `TwoCycleIdentifiability.lean`, `KeplerProjection.lean`, `AlgebraicSurface.lean`, `FiberDichotomy.lean`, `ThresholdRecovery.lean`, `HarishChandraOrbital.lean`, `HarishChandraPencil.lean`, `AlmostCoincidentHalos.lean`, `MinimaxCommon.lean`, `MinimaxSeparated.lean`, `MinimaxMerging.lean`).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

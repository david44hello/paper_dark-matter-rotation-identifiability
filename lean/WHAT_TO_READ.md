<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `DarkMatterRotationTarget.dark_matter_rotation_core_theorems`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `DarkMatterRotationTarget.dark_matter_rotation_core_theorems`, assembling all five pillars directly from the unconditional `DarkMatterRotation` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 11-row index mapping the unified target theorem and its 10 supporting unconditional declarations to Section 2, Theorems 1–7, Remark 1, Proposition 1, and Lemma 1 of *Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`DarkMatterRotation/`):**
   - `Core.lean` & `ModelAndMoments.lean` — Shared definitions for the recoil model, two-cycle velocity locus, Keplerian orbital clocks, linear PDOs, Harish-Chandra Schur series, and inhomogeneous Poisson point process minimax setup, plus the mass–`λ` bijection and zero-threshold weighted recoil-moment identity (Section 2).
   - `TwoCycleIdentifiability.lean` & `KeplerProjection.lean` — Full `K`-species identifiability on bivariate trigonometric uniqueness sets, annual-only (`b = 0`) negative control, additive periodic background elimination under arbitrary smooth degree-one clocks `M`, and oblique projection `L_{k,κ,l}` bounds (Theorems 1–2, Remark 1).
   - `AlgebraicSurface.lean` & `FiberDichotomy.lean` — Real algebraic-surface moment-identifiability dichotomy, order-`2D` annihilator `L_G`, quartic ideal generation and sharp minimal order `N_min = 8` on the two-cycle surface, `C¹` 3-cycle escape, and fixed-marginal fiber injectivity dichotomy (Theorem 3, Proposition 1).
   - `ThresholdRecovery.lean` — Positive-threshold always-visible recovery, unrestricted Chebyshev–Stieltjes crossing recovery above `λ > T / (4 C)`, and hidden-origin zero-signal barrier (Theorem 4).
   - `HarishChandraOrbital.lean`, `HarishChandraPencil.lean` & `AlmostCoincidentHalos.lean` — Cauchy–Binet determinant identity, unconditional pure-Mathlib type-`B_N` `SO(2N+1)` Harish-Chandra orbital integral, quaternionic-pencil 3D probability representation, confluent alternating identity, and compactly supported nonnegative `K`-species halo twins with `O(h b^{2K})` uniform full-spectrum agreement (Lemma 1, Theorem 5).
   - `MinimaxCommon.lean`, `MinimaxSeparated.lean` & `MinimaxMerging.lean` — Inhomogeneous Poisson point process Campbell identities, Hellinger/Le Cam lower bounds, and sharp matching separated `ℓ_∞` and merging `W_1` minimax rates (Theorems 6–7).
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (explicitly noting uniform `p = A = 1`, Theorem 6 lower bound on ordered `λ` with upper bound on both `λ` and `m(λ)`, and companion offline CPU numerical replay tables outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

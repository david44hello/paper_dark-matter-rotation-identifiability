# Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy

Lean 4 formalization of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25181465](https://doi.org/10.5281/zenodo.25181465)).

What can one detector that measures only recoil energies and times say about dark matter, if the masses, the number of species, the velocity distributions and the backgrounds are all unknown? One spectrum cannot separate mass from velocity. The paper uses that the detector moves on two tilted circles, with the Earth around the Sun and with the rotation of the Earth, and it studies what the spectra at all phases of both cycles determine.

**Nothing is taken from the literature as a hypothesis.** All theorems are proved from the definitions, with Lean's three standard axioms. This includes the orbital integral of Harish-Chandra for $`SO(2N+1)`$ and the lower bounds for the Poisson experiment.

## The model

A finite measure $`\rho`$ on pairs $`(\lambda,v)`$ describes the dark matter: $`\lambda`$ in a compact interval $`I=[\lambda_-,\lambda_+]`$ of positive numbers is an increasing function of the mass, and $`v\in\mathbb R^3`$ with $`|v|\le V`$ is the velocity. At the detector velocity $`c`$ the recoil spectrum is

```math
R(E,c)=B(E)+\int \frac{\mathbf 1\{0<E\le q\}}{\sqrt q}\,d\rho(\lambda,v),\qquad q=\lambda\,|v-c|^2,
```

with a background $`B`$. The detector velocity is $`c(\alpha,\delta)=a(e_1\cos\alpha+e_2\sin\alpha)+b(e_1\cos\delta+e_3\sin\delta)`$ with $`a,b>0`$ and unit vectors $`e_1\perp e_2,e_3`$, $`|e_2\cdot e_3|<1`$. The energy window ends at $`U\ge\lambda_+(V+a+b)^2`$.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has the definitions and ten theorems. It imports Mathlib only. The library in `lean/DarkMatterRotation/` proves the theorems, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) collects them.

| Paper | Lean | Result |
| --- | --- | --- |
| Section 2 | `sec2_model_and_moment_representation` | the map from mass to $`\lambda`$ and the moment identity, Eq. (1) |
| Theorem 1 | `thm1_two_cycle_identifiability` | without threshold and with a stationary background that is integrable on $`[0,U]`$: equal spectra give equal $`\lambda`$-marginals, and for finite mixtures equal masses and velocity measures, and backgrounds that are equal almost everywhere on $`(0,U]`$. Without the daily cycle this fails |
| Theorem 2 | `thm2_kepler_periodic_identifiability` | the same for sums of periodic backgrounds and a smooth clock with positive derivative. If the derivative is not constant, a projection with bounded norm removes the periodic background |
| Theorem 3 | `thm3_algebraic_surface_dichotomy` | without threshold, with spectra at all energies and stationary backgrounds of finite moments: general joint measures with compact support are determined if and only if no nonzero real polynomial vanishes on the set of detector velocities. Annihilators of order $`2D`$, and 8 as the smallest order for two cycles |
| Proposition 1 | `prop1_fixed_marginal_fiber_dichotomy` | the background sum is always determined almost everywhere. For a fixed marginal $`M`$ the joint measure is determined if and only if $`M`$ dominates no positive multiple of Lebesgue measure on an open interval in the mass interval |
| Theorem 4 | `thm4_positive_threshold_recovery` | with a threshold $`T>0`$: the conclusions of Theorem 2 if all species are always visible. Without this condition the part $`\lambda>T/(4C)`$ of the marginal, and for finite mixtures every species there, with the constant $`C`$ of the guide |
| Lemma 1 | `lem1_harish_chandra_quaternionic_pencil` | the orbital integral on $`SO(2N+1)`$, $`N\ge1`$, for nonnegative entries, as a determinant if the entries are distinct and $`t\ne0`$, and two cases with a probability measure on $`\mathbb R^3`$ |
| Theorem 5 | `thm5_almost_coincident_halos` | two nonnegative halos with $`K`$ species each, for a weight $`h>0`$. The first one with a background and the second one without differ by $`O(h\,b^{2K})`$. For the weighted moments $`Q_j(R)=(j+\frac12)\int_0^U E^{j-1/2}R(E)\,dE`$ of Eq. (1) the two spectra agree at the orders $`j`$ below $`2K`$ |
| Theorem 6 | `thm6_minimax_separated_masses` | the minimax rate $`\min(1,n^{-1/2}b^{-2K})`$ of the expected largest error for exposure $`n`$ and $`K\ge1`$ masses with a gap, whose weights lie between two positive bounds, if the mass interval has room for $`K`$ inner points with larger gaps and the envelope condition holds |
| Theorem 7 | `thm7_minimax_merging_masses` | the minimax rate $`\min(1,(n^{-1/2}b^{-2K})^{1/(2K-1)})`$ of the expected Wasserstein-1 distance for the $`\lambda`$-marginal, normalized to total weight 1, for at most $`K`$ masses without a gap, whose total weight lies between two positive bounds. The lower bound needs the envelope condition |

**Narrower than the paper in two places.** Theorem 5 is stated for radial densities with support in the outer shell of Eq. (15). The paper states Eq. (14) for every radial density with compact support. Theorem 4 (1) and Proposition 1 are stated for spectra at almost all phase pairs, not for a uniqueness set as in Theorem 1.

**Not covered:** the remarks, except for the case without a daily cycle in Remark 1, the examples that the paper lists after Eq. (7), and the numerical checks, the physical examples and the tables of Section 6.

The guide in the folder [`lean`](lean/README.md) explains the definitions, the conditions of each theorem and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.

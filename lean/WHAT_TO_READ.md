# What to read

This guide explains what the Lean files prove about *Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy* and where to look.

## The short version

1. All definitions are in `DarkMatterRotation/Core.lean`.
2. `RegistryChallenge.lean` has the same definitions and the ten theorems with open proofs, under the numbers of the paper.
3. The other files in `DarkMatterRotation/` have the proofs.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The definitions

- **Recoil model (Section 2).** `lambdaOfMass` and `massOfLambda` are the map from the mass to λ and its inverse. `recoilKernel E q` is $1/\sqrt q$ for $0 < E \le q$ and zero otherwise. `recoilSpectrum B ρ E c` is the spectrum with a stationary background, and `recoilSpectrumPhase` the one with a background that depends on both phases. `recoilMoment U k R` is $(k+\tfrac12)\int_0^U E^{k-1/2}R(E)\,dE$.
- **Dark matter.** `IsCompactJointMeasure` says that ρ is finite with support in $[\lambda_-,\lambda_+]\times\{|v|\le V\}$. `finiteMixture lam vel` is $\sum_j\delta_{\lambda_j}\otimes\rho_j$, and `IsFiniteMixtureSpec` says that the $\lambda_j$ increase strictly in the interval and that every $\rho_j$ is finite, not zero and supported in the ball.
- **Motion (Section 3.1).** `TwoCycleConfig` has the two speeds and the three unit vectors, `twoCycleVel` is the detector velocity of Eq. (2). `Cplus` and `Cminus` are $ab(1\pm d)/2$ with $d=e_2\cdot e_3$. `IsBivariateTrigUniquenessSet S` says that a trigonometric polynomial in two variables that vanishes on S has only zero coefficients.
- **Backgrounds (Section 3.2).** `SmoothDegreeOneLift M` is a smooth clock with $M(\alpha+2\pi)=M(\alpha)+2\pi$ and $M'>0$. `AdditivePeriodicBg M T U B` says that B is the sum of a stationary term and periodic terms in α, in δ and in δ − M(α), all integrable. `keplerProj` is the functional of Eq. (4), `clockA` and `clockDM` are the constants A and $D_M$ of the proof of Theorem 2.
- **Polynomials and operators (Section 3.3).** `VanishesOnSet G S`, `twoCycleQuartic` for the quartic of Theorem 3 (2), and `LinearPDO N` for linear differential operators of order at most N in the four variables (λ, v), with its action, its formal adjoint and `HasExactOrderOn`.
- **Orbital function (Section 4).** `harishChandraH N X Y t` is $H_N(X,Y;t)$, defined by its Schur series. `blockSkew` is the block diagonal skew matrix, `haarSO` the Haar probability measure on SO(d), `confluentWeight` the weight $d_i$ of Eq. (13), `radialMarginal1D` the marginal $p_\eta$ of Theorem 5.
- **Poisson experiment (Section 5).** `PPPConfig` is the space of finite lists of events, `poissonLaw Λ` the law of the Poisson process with a finite intensity Λ. `MinimaxSetup` collects the fixed data of Section 5, `BackgroundClass` is the class of backgrounds, `SeparatedClass` and `MergingClass` are the two classes of halos. `wasserstein1` is the Wasserstein-1 distance in its dual form, and `HasOuterShellRoom` is the envelope condition of Eq. (15).

## The theorems and their conditions

| Paper | Lean | File of the proof | Conditions to know |
| --- | --- | --- | --- |
| Section 2, Eq. (1) | `sec2_model_and_moment_representation` | `ModelAndMoments` | $k\ge1$, U above all recoil energies |
| Theorem 1 | `thm1_two_cycle_identifiability` | `TwoCycleIdentifiability` | threshold zero, stationary background, integrable on [0, U]. The background is determined almost everywhere on (0, U] |
| Theorem 2 | `thm2_kepler_periodic_identifiability` | `KeplerProjection` | $M'>0$ everywhere. For the projection also: $M'$ is not constant. The sum of the background terms is determined almost everywhere, not each term |
| Theorem 3 | `thm3_algebraic_surface_dichotomy` | `AlgebraicSurface` | full spectra, stationary backgrounds with finite moments. For three cycles: an invertible derivative at one point |
| Proposition 1 | `prop1_fixed_marginal_fiber_dichotomy` | `FiberDichotomy` | setting of Theorem 2 |
| Theorem 4 | `thm4_positive_threshold_recovery` | `ThresholdRecovery` | $C_-$ always, $C_+$ if $M'$ is not constant or the backgrounds do not depend on the phases |
| Section 4.1, Lemma 1 | `lem1_harish_chandra_quaternionic_pencil` | `HarishChandraOrbital`, `HarishChandraPencil` | nonnegative entries |
| Theorem 5 | `thm5_almost_coincident_halos` | `AlmostCoincidentHalos` | radial density in the outer shell, one halo with the background $B_0$ and the other one without. The velocity densities are stated as absolute continuity of the velocity measures |
| Theorem 6 | `thm6_minimax_separated_masses` | `MinimaxCommon`, `MinimaxSeparated` | weights in a fixed interval of positive numbers, always visible for T > 0. Lower bound: envelope condition and room for K points with larger gaps |
| Theorem 7 | `thm7_minimax_merging_masses` | `MinimaxCommon`, `MinimaxMerging` | total weight in a fixed interval of positive numbers, always visible for T > 0. Lower bound: envelope condition |

The conditions of Theorems 6 and 7 can hold together: for given a, b₀, I, K and T the envelope condition holds as soon as V and U are large enough, and the background class can be all additive periodic backgrounds with values between 0 and a bound.

## How the proofs go

1. **Top harmonics.** $|v-c(\alpha,\delta)|^2$ is a trigonometric polynomial whose coefficients at the mixed frequencies (1, 1) and (1, -1) are $C_-$ and $C_+$ and do not depend on v. So the coefficients of order (k, k) and (k, -k) of the k-th moment are $C^k\int\lambda^k\,dM$ with $C=C_-$ and $C=C_+$, and these numbers determine the marginal M. For finite mixtures the coefficients next to it determine the velocity measures.
2. **Backgrounds.** Stationary, annual and sidereal terms have no mixed frequencies. A term in δ − M(α) is removed by the choice of the channel if M is affine, and by the projection of Eq. (4) if it is not.
3. **Surfaces.** Without a vanishing polynomial the moments determine all polynomial moments of ρ. With one, the operator $L_G$ of Eq. (5) and its adjoint give perturbations that no spectrum sees. The order 8 follows from an inversion that turns the quartic into a polynomial of degree 8.
4. **Orbital integral.** The integral over SO(2N+1) is found with the heat equation on skew matrices, whose radial part is explicit.
5. **Halos and rates.** The alternating sum of Eq. (13) gives two halos whose spectra, up to a stationary background, differ by $O(b^{2K})$. The upper bounds use estimators of the moments, the lower bounds use this pair and the distance of the two Poisson laws.

## Where Lean and the paper differ

- **Theorem 5** is stated for radial densities with support in the outer shell. The paper states Eq. (14) for every radial density with compact support and uses the shell for Eq. (15).
- **Theorem 4 (1) and Proposition 1** are stated for spectra at almost all phase pairs, not for a uniqueness set as in Theorem 1.
- **Theorem 3 (1).** Lean states that the functions $L^*\chi$ have integral zero, give no signal at any velocity of S and span a space of infinite dimension. It does not state separately that they can be added to a positive density.
- **Theorem 3 (2).** The smallest order 8 is the lower bound of the third clause together with the second clause for the quartic.
- **Eq. (10)** defines $H_N$ by a quotient and continuation. Lean uses the Schur series and proves the quotient formula for distinct entries and $t\ne0$.

## What is not covered

- Remarks 1 to 3, except for the case b = 0 of Remark 1, and the examples that the paper lists after Eq. (7).
- The numerical checks and the physical examples of Section 6.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

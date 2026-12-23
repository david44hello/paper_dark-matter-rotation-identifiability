# Notes on scope

## Assumptions

No file declares an axiom, and no theorem has a published theorem as a hypothesis. The hypotheses are the conditions of the paper on the data. The table in [WHAT_TO_READ.md](WHAT_TO_READ.md) names them for each theorem.

## Can the conditions hold together?

- **Theorems 1 to 4, Proposition 1.** Every pair of speeds $a,b>0$, three unit vectors with the stated angles, an interval $[\lambda_-,\lambda_+]$, $V>0$ and a large U satisfy them. The set of all phase pairs is a uniqueness set, which is a part of Theorem 1.
- **Theorem 5.** For given nodes, $h>0$, $T\ge0$ and $\delta_0>0$ take U large and any smooth radial density with support in the shell.
- **Theorems 6 and 7.** Take $p=A=1$, a clock $M(\alpha)=\alpha$, and as background class all additive periodic backgrounds with values in $[0,B_{max}]$, with $B_{base}+\delta_{bg}\le B_{max}$. The envelope condition holds for large V and U.

## Conventions

- **Almost everywhere.** Spectra are functions of the energy and are compared for almost every energy, in Theorem 1 at each phase pair of the set, in Theorems 2 and 4 and Proposition 1 for almost every energy and phase pair. Backgrounds are determined almost everywhere.
- **Phases.** The phases run over $[0,2\pi]$ with the uniform probability measure.
- **Species.** A finite mixture has strictly increasing parameters $\lambda_j$, so populations with the same λ count as one species, as in the paper.
- **Masses.** For $0<\lambda<2m_N$ the mass is `massOfLambda`. In Theorem 6 the interval satisfies $\lambda_+<2m_N$.
- **Rates.** The rate of Theorems 6 and 7 is stated with an upper constant and a lower constant, both positive and independent of n and b. The lower constant exists under the envelope condition.
- **Measurable estimators.** An estimator of Theorem 7 has values in the measures on ℝ. Measurable means here that its Wasserstein-1 distance to every fixed probability measure with finite first moment is a measurable function of the events.

## Default values

Lean gives a value to every expression, for example 0 to the integral of a function that is not integrable. The hypotheses exclude these cases:

- **Quotients.** $\lambda_2/\lambda_1$ has $\lambda_1>0$. `massOfLambda` is used for $0<\lambda<2m_N$ only. $T/(4C)$ has $C=C_\pm>0$, because $a,b>0$ and $|d|<1$. In `keplerProj` the denominator is not zero for a clock that is not affine, which is a part of Theorem 2, and $D_M>0$. The weights of Eq. (13) have distinct nodes, the determinant formula has distinct entries and $t\ne0$. The exponent $1/(2K-1)$ has $K\ge1$.
- **Integrals of spectra.** The kernel is at most $1/\sqrt E$ and ρ is finite, so the integral over ρ exists for every $E>0$. The backgrounds are integrable on the window. In the equivalence of Theorem 3 their moments of all orders $k\ge1$ are integrable by hypothesis. In the moments of Theorem 5 the difference D is bounded, by the clause on its size.
- **Derivatives.** The clock is smooth. The operators act on smooth functions, and the adjoint acts on smooth test functions times polynomials.
- **Series.** The Schur series of $H_N$ converges for all real arguments, because of the factorials.
- **Distances.** The measurability of an estimator in Theorem 7 is asked only against probability measures with finite first moment, where `wasserstein1` is the Wasserstein-1 distance.
- **Suprema.** The marginal $p_\eta$ and its derivative of order 2m are continuous with compact support, so the suprema in Theorem 5 are finite. In `wasserstein1` the supremum is finite for probability measures with finite first moment. The estimators and the normalized marginals in Theorem 7 have one.
- **`toReal`.** The weights of the species and the total weight are finite, because the measures are finite. In Theorem 5 the weights of the constructed measures are positive numbers, so these measures are finite. The Poisson law is used for intensities that are finite, because p, A and the backgrounds are bounded and the window is bounded.
- **Normalization.** The total weight in Theorem 7 is at least $s_->0$, so the normalized marginal is a probability measure.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
